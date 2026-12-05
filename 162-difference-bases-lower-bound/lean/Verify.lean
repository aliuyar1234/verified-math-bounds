import DiffBases

open MeasureTheory Set

-- Each example also checks the declaration's type against the requested public interface.
example (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a - b = k) :
    (9737931 : ℝ) * n < 4000000 * (A.card : ℝ)^2 :=
  difference_basis_lower_bound n hn A hcov

example (f : ℝ → ℝ) (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hint : ∫ x, f x = 1) (hf_int : Integrable f) (m : ℝ)
    (hfloor : ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ ∫ x, f x * f (x+t)) :
    m < (4000000 : ℝ) / 9737931 :=
  autocorrelation_1c_upper_bound f hmeas hnn hint hf_int m hfloor

example (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a - b = k) :
    (24347 : ℝ) * n < 10000 * (A.card : ℝ)^2 :=
  restricted_ruler_lower_bound n hn A hsub hcov

#print axioms difference_basis_lower_bound
#print axioms autocorrelation_1c_upper_bound
#print axioms restricted_ruler_lower_bound
