import CoveringSystems.BandInitial
import CoveringSystems.BandHinge

namespace CoveringSystems.BandSieve
open DivisorModel StrikeGrid

structure Grid where
  size : Nat
  x : Nat → Nat
  place : Nat → Nat → Nat

def CurveValid (g : Grid) (bs : List PrimeStage) (r : Nat → Nat) :=
  ∀ i, i<g.size → heightHinge bs 1 (g.x i:Rat)*(scale:Rat) ≤ (r i:Rat)

def blend (g : Grid) (r : Nat → Nat) (i d t : Nat) :=
  let w := d*(g.x (i+1)-g.x i)
  let off := t-d*g.x i
  ceilQuot ((w-off)*r i+off*r (i+1)) w

def brackets (g : Grid) (i d t : Nat) :=
  decide (i+1<g.size ∧ 0<d ∧ g.x i<g.x (i+1) ∧ d*g.x i≤t ∧ t≤d*g.x (i+1))

private theorem chord (bs : List PrimeStage) {a b x y t : Rat} (ha : 0≤a) (hb : 0≤b)
    (line : a*x+b*y=(a+b)*t) :
    heightHinge bs 1 t*(a+b) ≤ heightHinge bs 1 x*a+heightHinge bs 1 y*b := by
  unfold heightHinge; rw [← expectation_scale,← expectation_scale,← expectation_scale,← expectation_add]
  apply expectation_ordered bs (by simp); intro ds _
  let h := (ds.length:Rat)
  have weight := Rat.add_nonneg ha hb
  have n0 (z : Rat) : 0≤max 0 (h-z) := by grind
  have hi (z : Rat) : h-z≤max 0 (h-z) := by grind
  have u := Rat.mul_nonneg (n0 x) ha
  have v := Rat.mul_nonneg (n0 y) hb
  have l := Rat.mul_le_mul_of_nonneg_right (hi x) ha
  have r := Rat.mul_le_mul_of_nonneg_right (hi y) hb
  change max 0 (1*h-t)*(a+b) ≤ max 0 (1*h-x)*a+max 0 (1*h-y)*b
  simp only [Rat.one_mul]
  have id : (h-t)*(a+b)=(h-x)*a+(h-y)*b := by grind only
  by_cases hh : 0≤h-t
  · rw [show max 0 (h-t)=h-t by grind,id]; grind only
  · rw [show max 0 (h-t)=0 by grind,Rat.zero_mul]; grind only

/-- Integer interpolation of the dyadic curve at t/d. -/
theorem blend_sound {bs : List PrimeStage} {g : Grid} {r : Nat → Nat} (valid : CurveValid g bs r)
    {i d t : Nat} (ok : brackets g i d t=true) :
    heightHinge bs 1 ((t:Rat)/(d:Rat))*(scale:Rat) ≤ (blend g r i d t:Rat) := by
  obtain ⟨index,positive,strict,lo,hi⟩ := of_decide_eq_true ok
  let x := g.x i
  let y := g.x (i+1)
  let w := d*(y-x)
  let off := t-d*x
  have yp : (y-x)+x=y := Nat.sub_add_cancel (Nat.le_of_lt strict)
  have rem : off+d*x=t := Nat.sub_add_cancel lo
  have endp : w+d*x=d*y := by dsimp [w]; rw [← Nat.mul_add,yp]
  have small : off≤w := by change t≤d*y at hi; omega
  have ed : (w-off)+off=w := Nat.sub_add_cancel small
  have wp : 0<w := Nat.mul_pos positive (Nat.sub_pos_of_lt strict)
  have D := Rat.div_mul_cancel (a:=(t:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr positive))
  have lift (a b c : Nat) (eq : a+b=c) : (a:Rat)+(b:Rat)=(c:Rat) := by
    simpa only [Rat.natCast_add] using congrArg (fun n : Nat => (n:Rat)) eq
  have ye := lift _ _ _ yp
  have delta := lift _ _ _ rem
  rw [Rat.natCast_mul] at delta
  have ed' := lift _ _ _ ed
  have extent : (w:Rat)=(d:Rat)*((y-x:Nat):Rat) := Rat.natCast_mul ..
  have line : ((w-off:Nat):Rat)*(x:Rat)+(off:Rat)*(y:Rat)=
      (((w-off:Nat):Rat)+(off:Rat))*((t:Rat)/(d:Rat)) := by
    rw [ed',extent]
    have right : (d:Rat)*((y-x:Nat):Rat)*((t:Rat)/(d:Rat))=((y-x:Nat):Rat)*(t:Rat) := by
      calc
        _ = ((y-x:Nat):Rat)*((t:Rat)/(d:Rat)*(d:Rat)) := by grind only
        _ = _ := by rw [D]
    rw [right]
    rw [← ye,← delta]
    have h : ((w-off:Nat):Rat)=(d:Rat)*((y-x:Nat):Rat)-(off:Rat) := by grind only
    rw [h]; grind only
  have C := chord bs (Rat.natCast_nonneg (a:=w-off)) (Rat.natCast_nonneg (a:=off)) line
  rw [ed'] at C
  have h := Rat.mul_le_mul_of_nonneg_right C (Rat.natCast_nonneg (a:=scale))
  have l := Rat.mul_le_mul_of_nonneg_left (valid i (by omega)) (Rat.natCast_nonneg (a:=w-off))
  have u := Rat.mul_le_mul_of_nonneg_left (valid (i+1) index) (Rat.natCast_nonneg (a:=off))
  change (w-off:Nat)*(heightHinge bs 1 (x:Rat)*(scale:Rat))≤_ at l
  change (off:Rat)*(heightHinge bs 1 (y:Rat)*(scale:Rat))≤_ at u
  apply roundUp wp
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind only

end CoveringSystems.BandSieve
