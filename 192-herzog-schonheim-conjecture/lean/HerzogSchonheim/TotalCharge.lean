module

public import HerzogSchonheim.Bands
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

private theorem all_fee_charge : ChargeTest {3,4,5,6,8,9,10,12,14} [2, 3, 5] {2,3,4,5,6,8,9,10,12,14,15,16,18,20,21,24,25} 26 (1237/10000) := by
  decide +kernel

private theorem pair_fee_charge : ChargeTest {6,8,9} [2, 3] {2,3,4,6,8,9,10,12,14,15,16,18,20,21} 22 (1237/10000) := by
  decide +kernel

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W

theorem all_fee (hp : density (theta n) (indices H univ) id ≤ 1237/10000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [2, 3, 5] t) : Price29 n H := by
  refine W.charged_test all_fee_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[21, 28, 35, 98],by decide +kernel⟩
  · exact ⟨[28, 35, 42, 63, 98, 147],by decide +kernel⟩
  · exact ⟨[35, 42, 56, 63, 98, 147],by decide +kernel⟩
  · exact ⟨[42, 56, 63, 70, 98, 147],by decide +kernel⟩
  · exact ⟨[56, 63, 70, 84, 98, 105, 147],by decide +kernel⟩
  · exact ⟨[63, 70, 84, 98, 105, 112, 147],by decide +kernel⟩
  · exact ⟨[70, 84, 98, 105, 112, 126, 147, 189],by decide +kernel⟩
  · exact ⟨[84, 98, 105, 112, 126, 140, 147, 175, 189],by decide +kernel⟩
  exact ⟨[98, 105, 112, 126, 140, 147, 168, 175, 189],by decide +kernel⟩

theorem pair_fee (hp : density (theta n) (indices H univ) id ≤ 1237/10000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [2, 3] t) : Price29 n H := by
  refine W.charged_test pair_fee_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨[42, 56, 63, 70, 98, 147],by decide +kernel⟩
  · exact ⟨[56, 63, 70, 84, 98, 105, 147],by decide +kernel⟩
  exact ⟨[63, 70, 84, 98, 105, 112, 147],by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
