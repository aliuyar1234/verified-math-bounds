module

public import HerzogSchonheim.TotalCharge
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

private theorem last_fifteen_charge : ChargeTest {9,10} [3, 5] {3,5,6,9,10,12,15,18,20,21,24,25,27,30} 31 (267/2000) := by
  decide +kernel

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W

theorem last_fifteen (hp : density (theta n) (indices H univ) id ≤ 267/2000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [3, 5] t) : Price29 n H := by
  refine W.charged_test last_fifteen_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ⟨[63, 70, 84, 105, 147, 245],by decide +kernel⟩
  exact ⟨[70, 84, 105, 126, 147, 189, 245],by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
