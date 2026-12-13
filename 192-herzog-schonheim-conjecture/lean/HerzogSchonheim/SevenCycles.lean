module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-! # The orders of even permutations on seven letters -/

public section
namespace HerzogSchonheim.Exponents
open Equiv.Perm

private theorem split_list (s : Multiset ℕ) : s = 0 ∨ ∃ a t, s = a ::ₘ t := by
  induction s using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons a t _ => exact .inr ⟨a,t,rfl⟩

private theorem small_lcm (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) (hs : s.sum ≤ 7)
    (he : (-1 : ℤˣ) ^ (s.sum + s.card) = 1) : s.lcm ≠ 10 ∧ s.lcm ≠ 15 ∧ s.lcm ≠ 21 := by
  rcases split_list s with rfl | ⟨a,s,rfl⟩
  · decide +kernel
  rcases split_list s with rfl | ⟨b,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    have ha := h.1
    interval_cases a <;> decide +kernel
  rcases split_list s with rfl | ⟨c,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    have ha := h.1
    have hb := h.2.1
    have ha' : a ≤ 5 := by omega
    have hb' : b ≤ 5 := by omega
    interval_cases a <;> interval_cases b <;>
      first | omega | decide +kernel | (revert he; decide +kernel)
  rcases split_list s with rfl | ⟨d,s,rfl⟩
  · simp only [Multiset.forall_mem_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at h hs
    have hh : a = 2 ∧ b = 2 ∧ c = 2 ∨ a = 2 ∧ b = 2 ∧ c = 3 ∨
        a = 2 ∧ b = 3 ∧ c = 2 ∨ a = 3 ∧ b = 2 ∧ c = 2 := by omega
    rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel
  simp only [Multiset.forall_mem_cons,Multiset.sum_cons] at h hs
  omega

theorem seven_orders (g : alternatingGroup (Fin 7)) : orderOf g ≠ 10 ∧ orderOf g ≠ 15 ∧ orderOf g ≠ 21 := by
  have he := mem_alternatingGroup.mp g.property
  rw [sign_of_cycleType] at he
  rw [← Subgroup.orderOf_coe g,← lcm_cycleType]
  exact small_lcm _ (fun _ h => two_le_of_mem_cycleType h)
    (by simpa using sum_cycleType_le g.val) he

theorem seven_card : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

end HerzogSchonheim.Exponents
