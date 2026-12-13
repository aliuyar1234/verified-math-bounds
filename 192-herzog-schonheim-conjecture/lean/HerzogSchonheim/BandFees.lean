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

private theorem omission_charge : ChargeTest {8,10,12,14} [2] {2,4,6,8,10,12,14,16,18,20,24,28,30,32} 33 (2753/20000) := by
  decide +kernel

private theorem mixture_charge : ChargeTest {8,10,12,14} [2, 15] {2,4,6,8,10,12,14,15,16,18,20,24,28,30} 31 (1657/12500) := by
  decide +kernel

private theorem mark_even_charge : ChargeTest {14,16,20} [8, 14, 20, 30, 36, 50, 54] {8,14,16,20,24,28,30,32,36,40,42} 43 (14203/100000) := by
  decide +kernel

theorem mark_mixed_charge : Charge [8, 14, 20, 30, 36, 50, 54, 105] {8,14,16,20,24,28,30,32,36} 37 (13847/100000) := by
  decide +kernel

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W

theorem omission (hp : density (theta n) (indices H univ) id ≤ 2753/20000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [2] t) : Price29 n H := by
  refine W.charged_test omission_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨[56, 70, 84, 98, 126],by decide +kernel⟩
  · exact ⟨[70, 84, 98, 112, 126],by decide +kernel⟩
  · exact ⟨[84, 98, 112, 126, 140],by decide +kernel⟩
  exact ⟨[98, 112, 126, 140, 168, 210],by decide +kernel⟩

theorem mixture (hp : density (theta n) (indices H univ) id ≤ 1657/12500)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [2, 15] t) : Price29 n H := by
  refine W.charged_test mixture_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨[56, 70, 84, 98, 105, 126],by decide +kernel⟩
  · exact ⟨[70, 84, 98, 105, 112, 126],by decide +kernel⟩
  · exact ⟨[84, 98, 105, 112, 126, 140],by decide +kernel⟩
  exact ⟨[98, 105, 112, 126, 140, 168],by decide +kernel⟩

theorem mark_even (hp : density (theta n) (indices H univ) id ≤ 14203/100000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [8, 14, 20, 30, 36, 50, 54] t) : Price29 n H := by
  refine W.charged_test mark_even_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨[98, 112, 140, 168, 210, 252, 378],by decide +kernel⟩
  · exact ⟨[112, 140, 168, 196, 210, 252, 294, 378, 686],by decide +kernel⟩
  exact ⟨[140, 168, 196, 210, 224, 252, 294, 378, 686],by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
