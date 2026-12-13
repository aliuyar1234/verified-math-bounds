module

public import HerzogSchonheim.PairCharge
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Rational bounds for restricted sets of marks -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {n : ℕ}


set_option maxHeartbeats 8000000

private theorem ten36_fee_charge : ChargeTest {20,25,30,36} [10, 15, 25, 36] {10,15,20,25,30,36,40,45,50,60,70,72,75} 76 (3/20) := by
  decide +kernel

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W

theorem ten36_fee (hp : density (theta n) (indices H univ) id ≤ 3/20)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [10, 15, 25, 36] t) : Price29 n H := by
  refine W.charged_test ten36_fee_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨[140, 175, 210, 252, 315, 490, 735],by decide +kernel⟩
  · exact ⟨[175, 210, 252, 280, 315, 490, 735],by decide +kernel⟩
  · exact ⟨[210, 252, 280, 315, 350, 490, 735],by decide +kernel⟩
  exact ⟨[252, 280, 315, 350, 420, 490, 525, 735],by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
