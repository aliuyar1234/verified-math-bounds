import DiffBases.TrigEnclosures

open Real Set

namespace DiffBases.Trig

private theorem cos_remainder (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |cos x - ∑ j ∈ Finset.range (n+1), (j.factorial:ℝ)⁻¹*x^j*iteratedDeriv j cos 0| ≤
      |x|^(n+1)/(n+1).factorial := by
  let s := uIcc 0 x
  have hc : ContDiff ℝ (n + 1 : ℕ) cos := contDiff_cos
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx.symm hc.contDiffOn
  have ht : taylorWithinEval cos n s 0 x =
      ∑ j ∈ Finset.range (n+1), (j.factorial:ℝ)⁻¹*x^j*iteratedDeriv j cos 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
      (contDiff_cos.contDiffAt) (left_mem_uIcc)]
    simp
  change _ - taylorWithinEval cos n s 0 x = _ at he
  rw [← ht, he, abs_div, abs_mul, abs_pow, sub_zero, abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using mul_le_mul_of_nonneg_right (abs_iteratedDeriv_cos_le_one (n+1) y) (pow_nonneg (abs_nonneg x) (n+1))

/-- The order-six lower bound is valid at every real argument. -/
theorem cos_lower_six (x : ℝ) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  have H := (abs_le.mp (cos_remainder 5 hx)).1
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, iteratedDeriv_succ,
    Real.deriv_sin, Real.deriv_cos, deriv.neg', even_two, ← abs_pow] at H
  rw [abs_of_nonneg (by positivity)] at H
  linarith

/-- The order-eight upper bound used by the directed distance routine. -/
theorem cos_upper_eight (x : ℝ) : cos x ≤ 1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  have H := (abs_le.mp (cos_remainder 7 hx)).2
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, iteratedDeriv_succ,
    Real.deriv_sin, Real.deriv_cos, deriv.neg', even_two, ← abs_pow] at H
  rw [abs_of_nonneg (by positivity)] at H
  linarith

end DiffBases.Trig
