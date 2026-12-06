import CoveringSystems.BandCheck
import CoveringSystems.BandErrors

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel

def GridSound (g : Grid) := g.x 0=0 ∧ 0<g.size ∧
  ∀ i, i<g.size → ∀ j, j<9 → ∀ d ∈ [2^j,3*2^j], d≠1 → brackets g (g.place d i) d (g.x i)=true

structure PacketValid (bs : List PrimeStage) (p : Packet) : Prop where
  twos : ∀ j,j<9 → BandSieve.twos ((bs.map sizeLaw).map lawWeights) j*(scale:Rat) ≤ (p.doubles j:Rat)
  triples : ∀ j,j<9 → oneThree ((bs.map sizeLaw).map lawWeights) j*(scale:Rat) ≤ (p.triples j:Rat)
  exception : exceptions (bs.map sizeLaw) 8*(scale:Rat) ≤ (p.rest:Rat)

private theorem interp_sound {g : Grid} {pre : List PrimeStage} {r : Nat → Nat} (old : CurveValid g pre r)
    (geometry : GridSound g) {i j d : Nat} (idx : i<g.size) (k : j<9) (choice : d∈[2^j,3*2^j]) :
    heightHinge pre 1 ((g.x i:Rat)/(d:Rat))*(scale:Rat) ≤ (interpolate g r i d:Rat) := by
  by_cases one : d=1
  · subst d; simpa [interpolate,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one] using old i idx
  · rw [interpolate,ite_eq_right one]; exact blend_sound old (geometry.2.2 i idx j k d choice one)

private theorem div_bound {a : Rat} {b : Nat} (h : a*(scale:Rat)≤(b:Rat)) : a≤(b:Rat)/(scale:Rat) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by decide : 0<scale))
  rwa [Rat.div_mul_cancel (by decide : (scale:Rat)≠0)]

private theorem cell_product {r w : Nat} {h : Rat} (bound : h*(scale:Rat)≤(r:Rat)) :
    ((w:Rat)/(scale:Rat)*h)*(scale:Rat)*(scale:Rat) ≤ ((w*r:Nat):Rat) := by
  have P := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a:=w))
  have C := Rat.div_mul_cancel (a:=(w:Rat)) (by decide : (scale:Rat)≠0)
  rw [Rat.natCast_mul]
  calc
    _ = ((w:Rat)/(scale:Rat)*(scale:Rat))*(h*(scale:Rat)) := by grind only
    _ ≤ _ := by rw [C]; exact P

private theorem scale_sum (xs : List Nat) (f : Nat → Rat) (k : Rat) :
    (xs.map f).sum*k=(xs.map (fun x => f x*k)).sum := by
  rw [Rat.mul_comm,← FixedLaw.sum_scale]; congr 1; apply List.map_congr_left; intro i _; exact Rat.mul_comm ..

private theorem sumCast (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum : Nat):Rat)=(xs.map (fun n => (f n:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem nextCurve_sound {g : Grid} (geometry : GridSound g) {pre bs : List PrimeStage} {r : Nat → Nat}
    (old : CurveValid g pre r) {p : Packet} (major : PacketValid bs p) :
    CurveValid g (pre++bs) (nextCell g r p) := by
  intro i idx
  let t := (g.x i:Rat)
  let f (d : Nat) := heightHinge pre 1 (t/(d:Rat))
  let contribution (j : Nat) := (p.doubles j:Rat)/(scale:Rat)*f (2^j)+(p.triples j:Rat)/(scale:Rat)*f (3*2^j)
  let amount (j : Nat) := p.doubles j*interpolate g r i (2^j)+p.triples j*interpolate g r i (3*2^j)
  have H := band_hinge_majorant pre bs 8 (t:=t) Rat.natCast_nonneg (fun j => (p.doubles j:Rat)/(scale:Rat))
    (fun j => (p.triples j:Rat)/(scale:Rat)) ((p.rest:Rat)/(scale:Rat))
    (fun j hj => div_bound (major.twos j (by omega))) (fun j hj => div_bound (major.triples j (by omega)))
    (div_bound major.exception)
  change heightHinge (pre++bs) 1 t≤((List.range 9).map contribution).sum+_ at H
  have B := Rat.mul_le_mul_of_nonneg_right H (Rat.mul_nonneg (Rat.natCast_nonneg (a:=scale)) (Rat.natCast_nonneg (a:=scale)))
  have F (j : Nat) (hj : j∈List.range 9) : contribution j*((scale:Rat)*(scale:Rat))≤(amount j:Rat) := by
    have le := List.mem_range.mp hj
    have l := cell_product (w:=p.doubles j) (interp_sound old geometry (i:=i) idx le (List.mem_cons_self (a:=2^j) ..))
    have r := cell_product (w:=p.triples j) (interp_sound old geometry (i:=i) (d:=3*2^j) idx le (by simp))
    unfold contribution amount; simp only [Rat.natCast_add]; dsimp only [f,t]; grind only
  have Z := old 0 geometry.2.1
  rw [geometry.1] at Z
  have C := cell_product (w:=p.rest) Z
  have L := FixedLaw.sum_bound F
  apply roundUp (by decide : 0<scale)
  change heightHinge (pre++bs) 1 t*(scale:Rat)*(scale:Rat) ≤ ((p.rest*r 0+((List.range 9).map amount).sum:Nat):Rat)
  rw [Rat.natCast_add,sumCast]
  rw [Rat.add_mul,scale_sum] at B
  grind only

end CoveringSystems.BandSieve
