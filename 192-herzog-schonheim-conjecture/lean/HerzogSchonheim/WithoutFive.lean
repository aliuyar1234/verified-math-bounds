module

public import HerzogSchonheim.MixedTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Repetition when five is absent, with unbounded exponents -/

public section
namespace HerzogSchonheim
open Finset
universe u v

namespace Window
variable {n : ℕ} {D : Finset ℕ} (W : Window n D)
include W

private theorem common_three (h6 : 6 ∉ D) (h : ∀ d ∈ D, 3 ∣ d) :
    cost n D ≤ rate n := by
  have he : ∀ e ∈ ({3,6} : Finset ℕ), e ∣ 6^6 ∧ 3 ∣ e := by decide
  have hh := cost_add W.pos W.div (E := {3,6}) (fun e he' => (he e he').1.trans W.pad)
    (by
      intro e he' d hd hde
      exact W.miss_six h6 d hd (hde.trans (by simp at he'; rcases he' with rfl | rfl <;> decide)))
  have hb : cost n (D ∪ {3,6}) ≤ cost n {3} :=
    cost_cover n fun d hd => ⟨3,mem_singleton_self _,(mem_union.mp hd).elim (h d)
      (fun he' => (he d he').2)⟩
  rw [cost_one W.pos (dvd_trans (by decide) W.pad)] at hb
  norm_num [Finset.sum_insert] at hb hh
  linarith [W.low]

private theorem common_two (h6 : 6 ∉ D) (h8 : 8 ∉ D) (h : ∀ d ∈ D, 2 ∣ d) :
    cost n D ≤ rate n := by
  by_cases h12 : 12 ∈ D
  · exact W.twelve h6 h8 h12 h
  let E : Finset ℕ := {2,4,6,8,12}
  have he : ∀ e ∈ E, e ∣ 6^6 ∧ 2 ∣ e ∧ 0 < e := by unfold E; decide
  have aux : ∀ e ∈ E, ∀ j ∈ range (e+1), 5 ≤ j → j ∣ e → j = 6 ∨ j = 8 ∨ j = 12 :=
    by unfold E; decide
  have hh := cost_add W.pos W.div (E := E) (fun e he' => (he e he').1.trans W.pad)
    (by
      intro e he' d hd hde
      rcases aux e he' d (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_dvd (he e he').2.2 hde))) (W.five d hd) hde with rfl | rfl | rfl
      · exact h6 hd
      · exact h8 hd
      · exact h12 hd)
  have hb : cost n (D ∪ E) ≤ cost n {2} :=
    cost_cover n fun d hd => ⟨2,mem_singleton_self _,(mem_union.mp hd).elim (h d)
      (fun he' => (he d he').2.1)⟩
  rw [cost_one W.pos (dvd_trans (by decide) W.pad)] at hb
  norm_num [E,Finset.sum_insert] at hb hh
  linarith [W.low]

theorem bound (hs : 972/1001 ≤ sparseRate (tailPrimes n)) : cost n D ≤ rate n := by
  by_cases h6 : 6 ∈ D
  · exact W.six h6
  by_cases h8 : 8 ∈ D
  · exact W.eight h8
  by_cases hm : ∃ p, Nat.Prime p ∧ ∀ d ∈ D, p ∣ d
  · obtain ⟨p,hp,h⟩ := hm
    by_cases h2 : p = 2
    · subst p
      exact W.common_two h6 h8 h
    by_cases h3 : p = 3
    · subst p
      exact W.common_three h6 h
    have h5 : 5 ≤ p := by
      have := hp.two_le
      have hu : p ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
      omega
    apply (cost_le W.pos).mpr
    have hl := hits_spacing (D := D) (k := 5) (pow_pos W.pos 2)
      (fun d hd => by rw [sq]; exact dvd_mul_of_dvd_left (W.div d hd) _)
      (fun d hd e he => ⟨p,h5,h d hd,h e he⟩)
    have hq : 5 * ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_left W.low (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ)]
  exact W.mixed hm h6 hs

end Window

theorem local_without_five {n : ℕ} (hn : 0 < n) (h6 : 6^6 ∣ n) (h5 : ¬5 ∣ n)
    (hc : n.primeFactors.card ≤ 5) : LocalBound.{u,v} n := by
  obtain ⟨hr,hs⟩ := tail_estimate hn (dvd_trans (by decide) h6) h5 hc
  intro A _ _ ha hA J _ H g P ht
  apply (cost_le hn).mp
  refine Window.bound ⟨hn,h6,h5,?_,?_,P.linked hA ht,hr⟩ hs
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (H i).index_dvd_card.trans ha
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hA _ (ht i)

theorem five_primes_without_five {G : Type u} [Group G] [Finite G]
    (ho : ¬5 ∣ Nat.card G) (hn : (Nat.card G).primeFactors.card ≤ 5)
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  by_cases h2 : 2 ∣ Nat.card G
  · by_cases h3 : 3 ∣ Nat.card G
    · have h6 : 6 ∣ Nat.card G := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
      have hd := pow_dvd_pow_of_dvd h6 6
      have hp := pow_pos (Nat.card_pos (α := G)) 6
      have hlt : 1 < Nat.card G ^ 6 := lt_of_lt_of_le (by decide : 1 < 6^6) (Nat.le_of_dvd hp hd)
      have h5 : ¬5 ∣ Nat.card G ^ 6 := fun h => ho ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)
      exact repetition_of_local hlt (dvd_pow_self _ (by decide : 6 ≠ 0))
        (local_without_five hp hd h5 (by rw [Nat.primeFactors_pow _ (by decide)]; exact hn)) hc P
    exact five_primes_without_three h3 hn hc H g P
  exact odd_five_primes h2 hn hc H g P

end HerzogSchonheim
