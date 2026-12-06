import CoveringSystems.BandWitness

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel HeightAtoms

private theorem delta_line (p a : Nat) :
    (a:Rat)/10000*((p-1:Nat):Rat)=((a*(p-1):Nat):Rat)/10000 := by
  rw [Rat.natCast_mul]; simp only [Rat.div_def]; grind only

theorem raw_hinge (pre : List PrimeStage) {p a : Nat} (hp : 1<p) (ha : a≤5000) :
    raw pre p a=
      heightHinge pre 1 (((a*(p-1):Nat):Rat)/10000)*
        (((p-1:Nat):Rat)⁻¹*(10000/((10000-a:Nat):Rat))) := by
  rw [raw_rate pre hp ha]
  unfold value
  let t := ((a*(p-1):Nat):Rat)/10000
  let c := ((p-1:Nat):Rat)⁻¹*(10000/((10000-a:Nat):Rat))
  have eq (ds : List Nat) : rate ((p-1:Nat):Rat) ((a:Rat)/10000) (10000/((10000-a:Nat):Rat)) ds.length =
      (max 0 (1*(ds.length:Rat)-t))*c := by
    rw [rate_call (Rat.natCast_pos.mpr (by omega)),delta_line]; simp [call,c,t]
  rw [funext eq,expectation_scale]; rfl

theorem raw_as_walk (pre : List PrimeStage) {p a : Nat} (hp : 1<p) (ha : a≤5000) :
    raw pre p a=walk pre (call (((a*(p-1):Nat):Rat)/10000)) 1 *
        (((p-1:Nat):Rat)⁻¹*(10000/((10000-a:Nat):Rat))) := by
  rw [raw_hinge pre hp ha]
  congr 1
  unfold heightHinge
  simp only [Rat.one_mul]
  exact walk_eq pre (call _) [1]

def endpointCheck (g : Grid) (r : Nat → Nat) (i p a q : Nat) :=
  decide (10000*blend g r i 10000 (a*(p-1)) ≤ q*((10000-a)*(p-1)))

theorem endpoint_sound {g : Grid} {pre : List PrimeStage} {r : Nat → Nat} (valid : CurveValid g pre r)
    {i p a q : Nat} (hp : 1<p) (ha : a≤5000)
    (bracket : brackets g i 10000 (a*(p-1))=true) (price : endpointCheck g r i p a q=true) :
    raw pre p a*(scale:Rat)≤(q:Rat) := by
  let x := ((p-1:Nat):Rat); let d := ((10000-a:Nat):Rat)
  have xp : 0<x := Rat.natCast_pos.mpr (by omega)
  have dp : 0<d := Rat.natCast_pos.mpr (by omega)
  have xi := Rat.mul_inv_cancel _ (Rat.ne_of_gt xp)
  have di := Rat.div_mul_cancel (a:=(10000:Rat)) (Rat.ne_of_gt dp)
  have ratio : (x⁻¹*(10000/d))*(d*x)=10000 := by
    calc
      _ = (x*x⁻¹)*(10000/d*d) := by grind only
      _ = _ := by rw [xi,di,Rat.one_mul]
  have B := blend_sound valid bracket
  have P := Rat.natCast_le_natCast.mpr (of_decide_eq_true price)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at P
  rw [raw_hinge pre hp ha]
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos dp xp)
  change heightHinge pre 1 _*(x⁻¹*(10000/d))*(scale:Rat)*(d*x) ≤ _
  change 10000*(blend g r i 10000 (a*(p-1)):Rat) ≤ (q:Rat)*(d*x) at P
  have eq (y : Rat) : y*(x⁻¹*(10000/d))*(scale:Rat)*(d*x) = 10000*(y*(scale:Rat)) := by
    calc
      _ = ((x⁻¹*(10000/d))*(d*x))*(y*(scale:Rat)) := by grind only
      _ = _ := by rw [ratio]
  rw [eq]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left B (by decide)) P

private theorem walk_pre_mono (pre : List PrimeStage) {f g : Nat → Rat} (bound : ∀ i,f i≤g i) (h : Nat) :
    walk pre f h≤walk pre g h := by
  induction pre generalizing h with
  | nil => exact bound _
  | cons b bs ih => exact mass_mono (law_positive b) (fun _ => ih _)

private theorem concat_walk (pre bs : List PrimeStage) (f : Nat → Rat) : walk (pre++bs) f=walk pre (walk bs f) := by
  induction pre with
  | nil => rfl
  | cons b pre ih => simp only [List.cons_append,walk,ih]

theorem rank_endpoint (pre bs : List PrimeStage) (b : PrimeStage)
    (same : ∀ c∈bs,c.depth=b.depth ∧ c.δ=b.δ ∧ b.prime≤c.prime)
    {p a n : Nat} (hp : 1<p) (ha : a≤5000) (hn : bs.length≤n) :
    (n:Rat)*raw (pre++bs) p a ≤ ((n-bs.length:Nat):Rat)*raw pre p a+
      (bs.length:Rat)*raw (pre++List.replicate n b) p a := by
  let t := ((a*(p-1):Nat):Rat)/10000
  let c := ((p-1:Nat):Rat)⁻¹*(10000/((10000-a:Nat):Rat))
  have positive : 0≤c := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))))
  have h := walk_pre_mono pre (dominate_walk bs b same (call t) (call_mono t)) 1
  rw [← concat_walk,← concat_walk] at h
  have chord := rank_chord (fun i => walk (pre++List.replicate i b) (call t) 1)
    (fun j => homogeneous_convex pre b t j 1) hn
  simp only [List.replicate_zero,List.append_nil] at chord
  have m := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=n))
  have combined := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m chord) positive
  simp only [raw_as_walk _ hp ha]; dsimp only [t,c] at combined
  grind only

end CoveringSystems.BandSieve
