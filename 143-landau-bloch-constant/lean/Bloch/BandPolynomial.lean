import Bloch.Hermite
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

open Polynomial Set Finset

namespace Bloch

private noncomputable def radialAffine (l d : ℝ) : ℝ[X] := C l + C d * X

private theorem affine_derivative (l d : ℝ) (n k : ℕ) :
    derivative^[k] ((radialAffine l d)^n) =
      C ((n.descFactorial k : ℝ)*d^k) * (radialAffine l d)^(n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
    have hd : (radialAffine l d).derivative = C d := by simp [radialAffine]
    rw [hd, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, pow_succ, map_mul, Nat.sub_sub]
    ring

/-- Truncated radial polynomial in the unit coordinate, with the low cubic
terms and the coefficient of each degree n + 4 retained separately. -/
noncomputable def bandPolynomial (low : ℝ[X]) (S : Finset ℕ) (c : ℕ → ℝ) (l d : ℝ) : ℝ[X] :=
  low + ∑ n ∈ S, C (c n) * (radialAffine l d)^(n+4)

/-- The whole-polynomial fourth derivative bound for the degree-80 and
degree-100 banks. It holds for every finite set of degrees. -/
theorem band_fourth_bound {low : ℝ[X]} (hlow : derivative^[4] low = 0)
    {S : Finset ℕ} {c : ℕ → ℝ} (hc : ∀ n ∈ S, |c n| ≤ 16)
    {l d h t : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) (he : l+d = h) (hh : h < 1)
    (ht : t ∈ Set.Icc 0 1) :
    |(derivative^[4] (bandPolynomial low S c l d)).eval t| ≤ 384*d^4/(1-h)^5 := by
  have hr : 0 ≤ l+d*t := by positivity [ht.1]
  have hrh : l+d*t ≤ h := by linarith [mul_le_mul_of_nonneg_left ht.2 hd]
  have hhn : 0 ≤ h := hr.trans hrh
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 4 (show ‖h‖ < 1 by simpa [abs_of_nonneg hhn])
  let B (n : ℕ) := ((n+4).choose 4 : ℝ) * h^n
  have hsum : ∑ n ∈ S, B n ≤ 1/(1-h)^5 := by
    exact sum_le_hasSum S (fun n _ => by positivity) hs
  have iter_add (a b : ℝ[X]) (k : ℕ) : derivative^[k] (a+b) = derivative^[k] a + derivative^[k] b := by
    simp only [← Module.End.pow_apply, map_add]
  simp only [bandPolynomial, iter_add, hlow, zero_add, iterate_derivative_sum,
    iterate_derivative_C_mul, affine_derivative, Nat.add_sub_cancel, eval_finsetSum,
    eval_mul, eval_C, eval_pow]
  simp only [radialAffine, eval_add, eval_mul, eval_C, eval_X]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ S, (384*d^4)*B n := by
      apply sum_le_sum
      intro n hn
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hd 4), abs_of_nonneg (pow_nonneg hr n), Nat.abs_cast]
      norm_num [B, Nat.factorial]
      have hpow := pow_le_pow_left₀ hr hrh n
      calc
        _ ≤ 16 * (24 * ((n+4).choose 4 : ℝ) * d^4 * h^n) := by gcongr; exact hc n hn
        _ = _ := by ring
    _ = (384*d^4) * ∑ n ∈ S, B n := (mul_sum ..).symm
    _ ≤ _ := by convert! mul_le_mul_of_nonneg_left hsum (show 0 ≤ 384*d^4 by positivity) using 1; ring

end Bloch
