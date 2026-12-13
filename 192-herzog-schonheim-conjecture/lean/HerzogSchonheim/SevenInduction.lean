module

public import HerzogSchonheim.SevenExtension
public import HerzogSchonheim.SevenReps

/-! # Induction from the trivial subgroup to the required orders -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup

theorem basic_rep : Reps 1 repr1 := by
  intro H hc
  have hh : H = ⊥ := eq_bot_of_card_eq H hc
  subst H
  refine ⟨1,[0],by simp [repr1],?_⟩
  intro x hx
  simp [mem_bot.mp hx,idx_one]

theorem assemble {n : ℕ} {L : Rows} (hs : n ∈ small) (hn : n ≠ 1) (hf : formed n L)
    (steps : ∀ b q : ℕ, b*q = n → q.Prime → ∃ T : Rows, formed b T ∧ Reps b T ∧ Lifts q T L) :
    Reps n L := by
  intro H hH
  subst n
  obtain ⟨B,hb,hp⟩ := small_step hs hn
  obtain ⟨T,ht,hr,hl⟩ := steps _ _ B.card_mul_index hp
  exact extension hp hf ht hr hl

theorem prime_options {n b q : ℕ} {l : List ℕ}
    (h : ∀ p ∈ List.range (n+1), Nat.Prime p → p ∣ n → p ∈ l)
    (hn : 0 < n) (he : b*q = n) (hp : q.Prime) : q ∈ l := by
  have hd : q ∣ n := he ▸ dvd_mul_left _ _
  exact h _ (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd))) hp hd

end HerzogSchonheim.Exponents.Alt7
