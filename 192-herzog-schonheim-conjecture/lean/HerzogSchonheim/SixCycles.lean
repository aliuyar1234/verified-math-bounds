module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-! # The orders of even permutations on six letters -/

public section
namespace HerzogSchonheim.Exponents
open Equiv.Perm

private theorem split_list (s : Multiset ℕ) : s = 0 ∨ ∃ a t, s = a ::ₘ t := by
  induction s using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons a t _ => exact .inr ⟨a,t,rfl⟩

private theorem small_lcm (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) (hs : s.sum ≤ 6)
    (he : (-1 : ℤˣ) ^ (s.sum + s.card) = 1) : s.lcm ≠ 6 ∧ s.lcm ≠ 15 := by
  rcases split_list s with rfl | ⟨a,s,rfl⟩
  · decide +kernel
  rcases split_list s with rfl | ⟨b,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    have ha := h.1
    interval_cases a <;> first | decide +kernel | (revert he; decide +kernel)
  rcases split_list s with rfl | ⟨c,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    have ha := h.1
    have hb := h.2.1
    have ha' : a ≤ 4 := by omega
    have hb' : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;>
      first | omega | decide +kernel | (revert he; decide +kernel)
  rcases split_list s with rfl | ⟨d,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    obtain ⟨rfl,rfl,rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    decide +kernel
  simp only [Multiset.forall_mem_cons,Multiset.sum_cons] at h hs
  omega

theorem six_orders (g : alternatingGroup (Fin 6)) : orderOf g ≠ 6 ∧ orderOf g ≠ 15 := by
  have he := mem_alternatingGroup.mp g.property
  rw [sign_of_cycleType] at he
  rw [← Subgroup.orderOf_coe g,← lcm_cycleType]
  exact small_lcm _ (fun _ h => two_le_of_mem_cycleType h)
    (by simpa using sum_cycleType_le g.val) he

theorem six_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

end HerzogSchonheim.Exponents
