import SpencerDiscrepancy.Phases

/-! Universal signing bounds for square real matrices with entries of absolute value at most one. -/

open SpencerDiscrepancy

theorem spencer_discrepancy_all_n
    (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧
      ∀ i, |∑ j : Fin n, A i j * e j| ≤ (2833771 / 1000000 : ℝ) * Real.sqrt (n : ℝ) :=
  (signed_bounds n hn A hA).1.mono (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

theorem spencer_discrepancy_asymptotic
    (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧
      ∀ i, |∑ j : Fin n, A i j * e j| ≤
        (2833183 / 1000000 : ℝ) * Real.sqrt (n : ℝ) + (213 / 1000 : ℝ) :=
  (signed_bounds n hn A hA).2

#print axioms spencer_discrepancy_all_n
#print axioms spencer_discrepancy_asymptotic
