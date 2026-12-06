import CoveringSystems.ProfileRow

namespace CoveringSystems.Early
open PrimeStage DivisorModel

def firstStage (H : Nat) : PrimeStage := ⟨2,by decide,H,1/10000,by decide +kernel,by decide +kernel⟩
def secondStage (H : Nat) : PrimeStage := ⟨3,by decide,H,1/10000,by decide +kernel,by decide +kernel⟩

private def sumColumn (p : Nat) (u gap : Rat) (ds : List Nat) : Rat :=
  (ds.map (fun d => ((column p d : Nat) : Rat)*u^14*gap)).sum

private theorem sumColumn_upper (b : PrimeStage) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    (ds.map (fun d => localLoad 13225 d b)).sum ≤ sumColumn b.prime b.u (inverseGap b) ds := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    have h := ih (fun q hq => hd q (by simp [hq]))
    have hl := columnAt_bound b (hd d (by simp)) 14 (b.depth+1)
    change localLoad 13225 d b ≤ ((column _ d : Nat) : Rat)*b.u^14*inverseGap b at hl
    simp only [sumColumn,List.map_cons,List.sum_cons] at h ⊢
    grind only

private theorem one_stage (b : PrimeStage) (ds : List Nat) :
    jointCost 13225 [b] ds ≤ Fibre.charge b.δ ((ds.map (fun d => localLoad 13225 d b)).sum) := by
  have h := saving_nonneg 13225 [b] ds
  have hz : mass (Exponent.positiveLaw b.u b.depth) (fun _ => (0 : Rat)) = 0 := by
    simpa only [Rat.mul_zero] using mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) 0
  simp only [saving,scalarCost,hz,Bellman.kernel,Rat.mul_zero,Rat.add_zero] at h
  grind only

def secondRow (e : Nat) : Rat :=
  Fibre.charge (1/10000) (sumColumn 3 (1/3) (1/2) (DivisorModel.extend 2 [1] e))

private theorem second_upper (H e : Nat) :
    jointCost 13225 [secondStage H] (DivisorModel.extend 2 [1] e) ≤ secondRow e := by
  let b := secondStage H
  have hi := sumColumn_upper b (DivisorModel.extend 2 [1] e) (positive_extend (by decide) (by simp) e)
  have he : b.u=1/3 := by change (3 : Rat)⁻¹=1/3; decide +kernel
  have hv : inverseGap b=1/2 := by change ((3 : Rat)-1)⁻¹=1/2; decide +kernel
  have ht := hinge_mono (δ := b.δ) b.delta_lt hi
  rw [he,hv] at ht
  exact Rat.le_trans (one_stage b _) ht

private def slope : Rat := 5000/9999

private theorem linear_second (H e : Nat) :
    jointCost 13225 [secondStage H] (DivisorModel.extend 2 [1] e) ≤ slope*((e : Rat)+1) := by
  have h := joint_linear 13225 [secondStage H] (DivisorModel.extend 2 [1] e) (positive_extend (by decide) (by simp) e)
  have hh : firstFactor (secondStage H) - 1 = slope := by
    change 1+Fibre.cap (1/10000)*((3 : Rat)-1)⁻¹-1=slope; decide +kernel
  rw [length_extend] at h
  change jointCost 13225 _ _ ≤ ((1*(e+1) : Nat) : Rat)*(firstFactor (secondStage H)*1-1) at h
  simp only [Nat.one_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.mul_one,hh] at h
  grind only

/-- At every exponent depth of at least sixty, the combined bound for primes 2 and 3
agrees to the last unit with the sum of their separate upward-rounded charges. -/
theorem two_prime_bound {H : Nat} (hH : 60 ≤ H) :
    jointCost 13225 [firstStage H,secondStage H] [1]*2^54 ≤ 16617067812724 := by
  let b := firstStage H
  have hl := sumColumn_upper b [1] (by simp)
  have he : b.u=1/2 := by change (2 : Rat)⁻¹=1/2; decide +kernel
  have hv : inverseGap b=1 := by change ((2 : Rat)-1)⁻¹=1; decide +kernel
  rw [he,hv] at hl
  have ha : sumColumn 2 (1/2) 1 [1] = 1/8192 := by decide +kernel
  rw [show b.prime=2 by rfl,ha] at hl
  have h := joint_row_upper 13225 b [secondStage H] [1] secondRow (X := secondRow 0) 60 hH
    (second_upper H 0) hl (show 0 ≤ slope by decide +kernel) (linear_second H) (fun e _ _ => second_upper H e)
  rw [he,hv] at h
  have hnum : Bellman.joint (1/10000) (1/8192) (1/2) (secondRow 0)
      (max (secondRow 0) (geometricRow (1/2) 1 secondRow slope 0 60))*2^54 ≤ 16617067812724 := by
    decide +kernel
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)) hnum

end CoveringSystems.Early
