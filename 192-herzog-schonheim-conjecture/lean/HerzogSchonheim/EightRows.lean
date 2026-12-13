module

public import HerzogSchonheim.DistantEight
public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Charging the missing multiples of fourteen in an eight-point action with a seven-point factor -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n : ℕ} {M : Finset ℕ} {β : ℚ}

private theorem eight_loss (hn : 0 < n) (hp : 210^8 ∣ n) (hr : 113/500 ≤ rate n)
    (hd : ∀ d ∈ M, d ∣ n ∧ 14 ∣ d)
    (E : Finset ℕ) (he : ∀ e ∈ E, e ∣ 210^8 ∧ 14 ∣ e ∧ ¬8 ∣ e)
    (hx : ∀ e ∈ E, ∀ d ∈ M, ¬d ∣ e) :
    cost n (insert 8 M) + 69/100 * cost n M ≤
    5/28 + 69/100 * (1/14) - 169/100 * (113/500 * ∑ e ∈ E, (e:ℚ)⁻¹) := by
  have he' (e : ℕ) (h : e ∈ E) := (he e h).1.trans hp
  have hh := cost_add hn (D := M) (E := E) (fun d h => (hd d h).1) he' hx
  have hm := hh.trans (cost_cover n (E := {14}) (fun d h =>
    ⟨_,mem_singleton_self _,(mem_union.mp h).elim (fun h => (hd d h).2) (fun h => (he d h).2.1)⟩))
  rw [cost_one hn ((by decide : 14 ∣ 210^8).trans hp)] at hm
  have hd' (d : ℕ) (h : d ∈ insert 8 M) : d ∣ n := by
    rcases mem_insert.mp h with rfl | h
    · exact (by decide : 8 ∣ 210^8).trans hp
    exact (hd d h).1
  have hu := cost_add hn hd' he' (by
    intro e h d h'
    rcases mem_insert.mp h' with rfl | h'
    · exact (he e h).2.2
    exact hx _ h _ h')
  have hv := hu.trans (cost_cover n (E := {8,14}) (by
    intro d h
    rcases mem_union.mp h with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact ⟨8,by simp,dvd_rfl⟩
      exact ⟨14,by simp,(hd _ h).2⟩
    exact ⟨14,by simp,(he _ h).2.1⟩))
  have hl : cost n {8,14} = 5/28 := by
    have ht : ∀ a ∈ [8,14], a ∣ 210^8 := by decide
    have h := ordinary_list hn [8,14] (fun a h => (ht _ h).trans hp) (one_dvd _)
    rw [show [8,14].toFinset.image (Nat.lcm 1) = {8,14} by decide] at h
    exact h.trans (by decide +kernel)
  have hc := mul_le_mul_of_nonneg_right hr (show 0 ≤ ∑ e ∈ E, (e:ℚ)⁻¹ from
    sum_nonneg fun _ _ => by positivity)
  norm_num at hm
  linarith only [hm,hv,hl,hc]

private theorem eight_rows (hn : 0 < n) (hp : 210^8 ∣ n) (hr : 113/500 ≤ rate n)
    (hβ : 0 ≤ β) (hd : ∀ d ∈ M, d ∣ n ∧ 14 ∣ d ∧ 7 * (d:ℚ)⁻¹ ≤ β)
    (h14 : 14 ∉ M) (h70 : 28 ∈ M → 70 ∉ M) :
    cost n (insert 8 M) + 69/100 * cost n M ≤ 339/2000 * (1 + 69/100 * β) := by
  have step (E : Finset ℕ) (v : ℚ) (hv : v ≤ β)
      (he : ∀ e ∈ E, e ∣ 210^8 ∧ 14 ∣ e ∧ ¬8 ∣ e)
      (hx : ∀ e ∈ E, ∀ d ∈ M, ¬d ∣ e)
      (ht : 5/28 + 69/100 * (1/14) - 169/100 * (113/500 * ∑ e ∈ E, (e:ℚ)⁻¹) ≤
        339/2000 * (1+69/100*v)) :
      cost n (insert 8 M) + 69/100 * cost n M ≤ 339/2000 * (1+69/100*β) :=
    (eight_loss hn hp hr (fun d h => ⟨(hd d h).1,(hd d h).2.1⟩) E he hx).trans
      (ht.trans (by linarith))
  have check (E : Finset ℕ) (he : ∀ e ∈ E, 1 ≤ e ∧ e ≤ 84)
      (ht : ∀ d ∈ Icc 1 84, 14 ∣ d → (∃ e ∈ E, d ∣ e) → d ∉ M) :
      ∀ e ∈ E, ∀ d ∈ M, ¬d ∣ e := by
    intro e h d h' hde
    have h1 := Nat.pos_of_dvd_of_pos hde (he _ h).1
    have h2 := (Nat.le_of_dvd (he _ h).1 hde).trans (he _ h).2
    exact ht d (mem_Icc.mpr ⟨h1,h2⟩) (hd _ h').2.1 ⟨e,h,hde⟩ h'
  by_cases h28 : 28 ∈ M
  · have := h70 h28
    refine step {14,70} (7 * ((28:ℕ):ℚ)⁻¹) (hd _ h28).2.2 (by decide) (check _ (by decide) ?_)
      (by decide +kernel)
    intro d hd hu hv
    have h := (by decide : ∀ d ∈ Icc 1 84, 14 ∣ d → (∃ e ∈ ({14,70} : Finset ℕ), d ∣ e) →
      d = 14 ∨ d = 70) d hd hu hv
    rcases h with rfl | rfl <;> assumption
  by_cases h42 : 42 ∈ M
  · refine step {14,28} (7 * ((42:ℕ):ℚ)⁻¹) (hd _ h42).2.2 (by decide) (check _ (by decide) ?_)
      (by decide +kernel)
    intro d hd hu hv
    have h := (by decide : ∀ d ∈ Icc 1 84, 14 ∣ d → (∃ e ∈ ({14,28} : Finset ℕ), d ∣ e) →
      d = 14 ∨ d = 28) d hd hu hv
    rcases h with rfl | rfl <;> assumption
  by_cases hs : 70 ∈ M ∨ 84 ∈ M
  · have hv : 1/12 ≤ β := by
      rcases hs with h | h
      · exact le_trans (by decide +kernel) (hd _ h).2.2
      exact le_trans (by decide +kernel) (hd _ h).2.2
    refine step {14,28,42} (1/12) hv (by decide) (check _ (by decide) ?_) (by decide +kernel)
    intro d hd hu hv
    have h := (by decide : ∀ d ∈ Icc 1 84, 14 ∣ d → (∃ e ∈ ({14,28,42} : Finset ℕ), d ∣ e) →
      d = 14 ∨ d = 28 ∨ d = 42) d hd hu hv
    rcases h with rfl | rfl | rfl <;> assumption
  refine step {14,28,42,70,84} 0 hβ (by decide) (check _ (by decide) ?_) (by decide +kernel)
  intro d hd hu hv
  have h := (by decide : ∀ d ∈ Icc 1 84, 14 ∣ d →
    (∃ e ∈ ({14,28,42,70,84} : Finset ℕ), d ∣ e) →
    d = 14 ∨ d = 28 ∨ d = 42 ∨ d = 70 ∨ d = 84) d hd hu hv
  rcases h with rfl | rfl | rfl | rfl | rfl <;> tauto

end HerzogSchonheim.Exponents
