module

public import Track175.Residual.Identity
public import Track175.Residual.Payments
public import Track175.Residual.Direct.All

@[expose] public section

namespace Track175.Words
open Elimination

theorem lower_psd (l : ℕ) : PSD (lower l) := by
  unfold lower
  split
  · exact low_psd (by assumption)
  · exact high_psd l

/-- All harmonic degrees, including the two analytic parity continuations. -/
theorem residual_psd (l : ℕ) (x : Vector) : 0 ≤ residual l x := by
  rw [residual_identity]
  exact add_nonneg (lower_psd l x) (dominance valid_entries passes_all l x)

end Track175.Words
