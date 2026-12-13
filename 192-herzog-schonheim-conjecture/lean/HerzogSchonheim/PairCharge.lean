module

public import HerzogSchonheim.FamilyCharge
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

private theorem basic_charge : ChargeTest {4,5,6,7} [1] {1,2,3,4,5,6,7,8,9,10,12,14,15,16,18} 19 (11331/100000) := by
  decide +kernel

private theorem wide_fee_charge : ChargeTest {6,7} [2, 7] {2,4,6,7,8,10,12,14,16,18,20,21,24} 25 (6429/50000) := by
  decide +kernel

private theorem fourteen_fee_charge : ChargeTest {14} [7, 8] {7,8,14,16,21,24,28,32,35,40,42,48} 49 (1441/10000) := by
  decide +kernel

theorem seven_charge : Charge [7] {7} 8 (143/1000) := by
  decide +kernel

theorem ten16_charge : Charge [10, 15, 25, 16] {10,15,16,20,25,30,32,40} 41 (18/125) := by
  decide +kernel

theorem ten81_charge : Charge [10, 15, 25, 81] {10,15,20,25,30} 31 (73/500) := by
  decide +kernel

theorem ten48_charge : Charge [10, 15, 25, 48] {10,15,20,25,30,40} 41 (73/500) := by
  decide +kernel

theorem tenActive_charge : Charge [6, 10, 45] {6,10} 11 (13/100) := by
  decide +kernel

theorem fifteen_charge : Charge [3, 5] {3,5,6,9,10,12,15,18} 19 (1/8) := by
  decide +kernel

theorem even_charge : Charge [2] {2,4,6,8,10,12,14,16} 17 (253/2000) := by
  decide +kernel

theorem nine_charge : Charge [3] {3,6,9} 10 (1/8) := by
  decide +kernel

theorem eighteen_charge : Charge [9, 12, 16] {} 1 (253/2000) := by
  decide +kernel

theorem twenty_charge : Charge [10, 45, 6, 16] {6,10,12} 13 (253/2000) := by
  decide +kernel

theorem five_charge : Charge [5] {5,10,15} 16 (7/50) := by
  decide +kernel

theorem tenPair_charge : Charge [5, 6] {5,6,10,12,15,18,20,24,25} 26 (27/200) := by
  decide +kernel

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W

theorem basic (hp : density (theta n) (indices H univ) id ≤ 11331/100000) : Price29 n H := by
  refine W.charged_test basic_charge ?_ hp (fun _ _ _ _ => ⟨1,by simp,one_dvd _⟩)
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨[28, 35, 42, 49, 63],by decide +kernel⟩
  · exact ⟨[35, 42, 49, 56, 63],by decide +kernel⟩
  · exact ⟨[42, 49, 56, 63, 70],by decide +kernel⟩
  exact ⟨[49, 56, 63, 70, 84, 105],by decide +kernel⟩

theorem wide_fee (hp : density (theta n) (indices H univ) id ≤ 6429/50000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [2, 7] t) : Price29 n H := by
  refine W.charged_test wide_fee_charge ?_ hp hS
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ⟨[42, 49, 56, 70],by decide +kernel⟩
  exact ⟨[49, 56, 70, 84, 126],by decide +kernel⟩

theorem fourteen_fee (hp : density (theta n) (indices H univ) id ≤ 1441/10000)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList [7, 8] t) : Price29 n H := by
  refine W.charged_test fourteen_fee_charge ?_ hp hS
  intro t ht
  simp at ht
  subst t
  exact ⟨[98, 112, 147, 168, 343],by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
