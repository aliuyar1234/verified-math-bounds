import CoveringSystems.RoughPrefix

namespace CoveringSystems.Rough

/-- At height h, the unrestricted numerator that can be removed consists
of the threshold plus the excluded columns, capped by the entire numerator. -/
def debit (p a h miss : Nat) : Nat :=
  min (δScale*(h*p^2)) (a*den p + δScale*miss)

theorem debit_mono (p a : Nat) {h k miss more : Nat} (hh : h ≤ k) (hm : miss ≤ more) :
    debit p a h miss ≤ debit p a k more := by
  have height := Nat.mul_le_mul_left δScale (Nat.mul_le_mul_right (p^2) hh)
  have debitBound := Nat.mul_le_mul_left δScale hm
  unfold debit; omega

theorem debit_split {p : Nat} (hp : 1 ≤ p) (a : Nat) (ds : List Nat) :
    hinge p a (load p ds) + debit p a ds.length (excluded p ds) = δScale*(ds.length*p^2) := by
  have he := congrArg (δScale * ·) (load_add_excluded hp ds)
  rw [Nat.mul_add] at he
  unfold hinge debit
  omega

end CoveringSystems.Rough

namespace CoveringSystems.DivisorModel
open PrimeStage Rough

private theorem load_times_den (b : PrimeStage) (hp : 29 ≤ b.prime)
    (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    linearValue (fun d => localLoad 13225 d b) ds * (den b.prime : Rat) ≤ (load b.prime ds : Rat) := by
  have hd : 0 < den b.prime := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  induction ds with
  | nil => simp [linearValue,load]
  | cons d ds ih =>
    have hcol := Rat.mul_le_mul_of_nonneg_right (Geometric.rough_load_le b hp (pos d (by simp)))
      (Rat.natCast_nonneg (a := den b.prime))
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))] at hcol
    have hrest := ih (fun x hx => pos x (by simp [hx]))
    simp only [linearValue,List.map_cons,List.sum_cons,load,Rat.natCast_add] at hrest ⊢
    grind only

/-- One integer inequality certifies both clipped subtractions from the
unrestricted first moment in a scalar row. It holds at every exponent depth. -/
theorem priced_debit (b : PrimeStage) (hp : 29 ≤ b.prime) {a : Nat}
    (ha : a < 10000) (hs : b.δ = (a : Rat)/10000)
    (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    priced b ds * (((10000-a)*den b.prime : Nat) : Rat) +
        (debit b.prime a ds.length (excluded b.prime ds) : Rat) ≤
      ((δScale*(ds.length*b.prime^2) : Nat) : Rat) := by
  have loadBound := load_times_den b hp ds pos
  have split := congrArg (fun n : Nat => (n : Rat)) (debit_split (by omega : 1 ≤ b.prime) a ds)
  rw [Rat.natCast_add] at split
  have hNat : 10000 - a + a = 10000 := by omega
  have hCast := congrArg (fun n : Nat => (n : Rat)) hNat
  rw [Rat.natCast_add] at hCast
  have hcap : Fibre.cap b.δ * ((10000-a : Nat) : Rat) = 10000 := by
    have h := Fibre.cap_cancel b.delta_lt
    rw [hs] at h ⊢
    grind only
  have hsub : (δScale*(load b.prime ds) : Rat) - (a*den b.prime : Nat) ≤
      (hinge b.prime a (load b.prime ds) : Rat) := by
    have n : δScale*load b.prime ds ≤ hinge b.prime a (load b.prime ds)+a*den b.prime := by
      unfold hinge; omega
    have c := Rat.natCast_le_natCast.mpr n
    simp only [Rat.natCast_mul,Rat.natCast_add] at c ⊢
    grind only
  unfold priced Fibre.charge
  rw [Rat.natCast_mul]
  split
  · have := Rat.natCast_nonneg (a := hinge b.prime a (load b.prime ds))
    grind only
  · have eqn (x : Rat) :
        (x-b.δ)*Fibre.cap b.δ*(((10000-a : Nat) : Rat)*(den b.prime : Rat)) =
        10000*(x*(den b.prime : Rat))-(a : Rat)*(den b.prime : Rat) := by
      calc
        _ = (x-b.δ)*(Fibre.cap b.δ*((10000-a : Nat) : Rat))*(den b.prime : Rat) := by grind only
        _ = _ := by rw [hcap,hs]; grind only
    rw [eqn]
    simp only [Rat.natCast_mul] at hsub
    change 10000*(load b.prime ds : Rat)-_ ≤ _ at hsub
    grind only

/-- A lower bound on any retained height and exclusion census gives an upper
bound on the next scalar charge in the actual scheduled recurrence. -/
theorem scalar_debit_step (pre : List PrimeStage) (b : PrimeStage) (hp : 29 ≤ b.prime)
    {a : Nat} (ha : a < 10000) (hs : b.δ = (a : Rat)/10000)
    (h m : List Nat → Nat) (hh : ∀ ds, h ds ≤ ds.length)
    (hm : ∀ ds, m ds ≤ excluded b.prime ds) :
    expectation pre (priced b) [1] * (((10000-a)*den b.prime : Nat) : Rat) +
      expectation pre (fun ds => (debit b.prime a (h ds) (m ds) : Rat)) [1] ≤
      ((pre.map firstFactor).prod * (δScale*b.prime^2 : Nat)) := by
  let k : Rat := ((10000-a)*den b.prime : Nat)
  let r : Rat := (δScale*b.prime^2 : Nat)
  have he := expectation_ordered pre (ds := [1]) (by simp)
    (f := fun ds => priced b ds*k+(debit b.prime a (h ds) (m ds) : Rat))
    (g := fun ds => (ds.length : Rat)*r) (by
      intro ds pos
      have hd := priced_debit b hp ha hs ds pos
      have hc := Rat.natCast_le_natCast.mpr (debit_mono b.prime a (hh ds) (hm ds))
      simp only [Rat.natCast_mul] at hd
      dsimp only [k,r]; simp only [Rat.natCast_mul]; grind only)
  rw [expectation_add,expectation_scale,expectation_scale] at he
  have hb := mean_height pre [1]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul] at hb
  have hmul := Rat.mul_le_mul_of_nonneg_right hb (show 0 ≤ r from Rat.natCast_nonneg)
  exact Rat.le_trans he hmul

end CoveringSystems.DivisorModel
