module

public import FEI.Activation
public import FEI.Ladder

/-! The numerical statement for the conditional gap distribution. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Real

def R10 : Prop := ∀ (x : ℝ) (u : ℕ → ℝ) (m : ℕ), 0 ≤ x →
    (∀ d ≤ m, 0 ≤ u d ∧ u d ≤ cap d) →
    (∀ d ≤ m, ∀ A : ℝ, SlopeOK d A → u d ≤ 1/2^d + A*x) →
    activation x + log 3 * u m + (∑ j ∈ range m, gapJump (j+1)*u (j+1)) ≤ log 12

end FEI
