import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Positivity

namespace Polya

/-- Grid index of the lower endpoint for the n-th root of num / den. -/
def outwardRoot (n scale num den : ℕ) := Nat.nthRoot n (scale^n*num/den)

theorem outward_root {n scale num den : ℕ} (hn : 0 < n) (hd : 0 < den) :
    (outwardRoot n scale num den)^n * den ≤ scale^n*num ∧
    scale^n*num < (outwardRoot n scale num den + 1)^n * den := by
  constructor
  · apply (Nat.le_div_iff_mul_le hd).mp
    exact Nat.pow_nthRoot_le_iff.mpr (.inl hn.ne')
  · apply (Nat.div_lt_iff_lt_mul hd).mp
    exact Nat.lt_pow_nthRoot_add_one hn.ne' _

end Polya
