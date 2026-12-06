import CoveringSystems.Unrestricted

namespace CoveringSystems.Early
open PrimeStage DivisorModel

/-- The arithmetic column in the early-prime evaluator bounds every actual exponent depth. -/
theorem columnAt_bound (b : PrimeStage) {d : Nat} (hd : 0 < d) (depth n : Nat) :
    Geometric.finite 13225 d b.prime b.u n ≤ ((columnAt b.prime d depth : Nat) : Rat)*b.u^depth*inverseGap b := by
  have hu := Rat.le_of_lt b.u_pos
  have hv := Rat.le_of_lt (inverseGap_pos b)
  have all (m h : Nat) (hm : 0 < m) : Geometric.finite 13225 m b.prime b.u h ≤ inverseGap b := by
    apply Geometric.finite_le hu (by have := b.oneLt; omega) (fun _ => inverseGap b) (fun _ _ => hv) _ hm
    intro x _; have := inverseGap_identity b; split <;> grind only
  induction depth generalizing d n with
  | zero => simpa [columnAt] using all d n hd
  | succ depth ih =>
    by_cases h : 13225 ≤ d*b.prime
    · have hcan := PrimeStep.power_inv_cancel (p := b.prime) (by have := b.oneLt; omega) (depth+1)
      simp only [columnAt,ite_eq_left h]
      change _ ≤ ((b.prime^(depth+1) : Nat) : Rat)*(b.prime : Rat)⁻¹^(depth+1)*inverseGap b
      rw [hcan, Rat.one_mul]; exact all d n hd
    · simp only [columnAt,ite_eq_right h]
      cases n with
      | zero => exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hu)) hv
      | succ n =>
        rw [Geometric.finite_step, ite_eq_right h, Rat.zero_add, Rat.pow_succ]
        have H := Rat.mul_le_mul_of_nonneg_left (ih (d := d*b.prime) (Nat.mul_pos hd (by have := b.oneLt; omega)) n) hu
        grind only

/-- A direct verification of the full first-prime scalar charge, uniformly in the chosen period. -/
theorem first_prime_bound (n : Nat) :
    Fibre.charge (1/10000) (Geometric.finite 13225 1 2 (1/2) n)*2^54 ≤ 397623166921 := by
  let b : PrimeStage := ⟨2,by decide,0,1/10000,by decide +kernel,by decide +kernel⟩
  have H := columnAt_bound b (d := 1) (by decide) 14 n
  have hu : b.u=1/2 := by decide +kernel
  have hv : inverseGap b=1 := by decide +kernel
  change Geometric.finite 13225 1 2 b.u n ≤ (columnAt 2 1 14 : Rat)*b.u^14*inverseGap b at H
  rw [hu,hv,show columnAt 2 1 14=2 by decide] at H
  have h := hinge_mono (δ := 1/10000) (by decide +kernel) H
  have hc : Fibre.charge (1/10000) ((2 : Rat)*(1/2)^14*1)*2^54 ≤ 397623166921 := by decide +kernel
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (by decide +kernel)) hc

end CoveringSystems.Early
