import MartonPFR.Tensor
import MartonPFR.Terminal

open scoped Pointwise

namespace MartonPFR

/-- Apply the uniform-law transfer and substitute the rounded rational exponent. -/
theorem covering_below_five_of_kl (n : ℕ)
    (hKL : KLSubgroupBound (Fin n → ZMod 2) klExponent)
    (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent := by
  rw [coveringExponent_eq]
  exact covering_of_kl_subgroup_bound (by norm_num [klExponent]) hKL A hA

end MartonPFR
