module

public import HerzogSchonheim.SixEight
public import HerzogSchonheim.LocalArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The common-prime and mixed cases for the residual -/

public section
namespace HerzogSchonheim
open Finset
universe u v

/-- In a group of minimum degree five a disjoint family misses either
six or eight, in addition to two and four. -/
theorem even_bound {n : ℕ} {D : Finset ℕ} (hn : 0 < n) (h24 : 24 ∣ n)
    (hr : 4 / 15 ≤ rate n) (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 5 ≤ d)
    (h68 : 6 ∈ D → 8 ∉ D) (he : ∀ d ∈ D, 2 ∣ d) :
    ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n := by
  have hr' := mul_le_mul_of_nonneg_left hr (sq_nonneg (n : ℚ))
  by_cases h : 6 ∈ D
  · have hb := omit_classes hn hd he {2,4,8}
      (fun e hmem => by
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> exact ⟨dvd_trans (by decide) h24, by decide⟩)
      (fun e hmem d hd' hdv => by
        have hmin := hm d hd'
        have hu : e = 2 ∨ e = 4 ∨ e = 8 := by simpa using hmem
        have hl : d ≤ e := Nat.le_of_dvd (by omega) hdv
        have hne : d ≠ 8 := fun hd8 => h68 h (hd8 ▸ hd')
        have h6 : ¬6 ∣ 8 := by decide
        have h2 := he d hd'
        have ed : d = 6 := by omega
        exact h6 (by rw [ed, show e = 8 by omega] at hdv; exact hdv))
    norm_num [Finset.sum_insert] at hb
    linarith
  · have hb := omit_classes hn hd he {2,4,6}
      (fun e hmem => by
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> exact ⟨dvd_trans (by decide) h24, by decide⟩)
      (fun e hmem d hd' hdv => by
        have hmin := hm d hd'
        have hu : e = 2 ∨ e = 4 ∨ e = 6 := by simpa using hmem
        have hl : d ≤ e := Nat.le_of_dvd (by omega) hdv
        have hne : d ≠ 6 := fun hd6 => h (hd6 ▸ hd')
        have h2 := he d hd'
        omega)
    norm_num [Finset.sum_insert] at hb
    linarith [sq_nonneg (n : ℚ)]

theorem common_bound {n : ℕ} {D : Finset ℕ} (hn : 0 < n)
    (h24 : 24 ∣ n ∨ (4 ∣ n ∧ 2 / 7 ≤ rate n))
    (hr : 4 / 15 ≤ rate n) (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 5 ≤ d)
    (h68 : 6 ∈ D → 8 ∉ D) {q : ℕ} (hp : q.Prime) (he : ∀ d ∈ D, q ∣ d) :
    ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n := by
  have hr' := mul_le_mul_of_nonneg_left hr (sq_nonneg (n : ℚ))
  by_cases h2 : q = 2
  · subst q
    rcases h24 with h24 | ⟨h4, hr4⟩
    · exact even_bound hn h24 hr hd hm h68 he
    have hb := omit_classes hn hd he {2,4}
      (fun e hmem => by
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact ⟨dvd_trans (by decide) h4, by decide⟩)
      (fun e hmem d hd' hdv => by
        have hmin := hm d hd'
        have hu : e = 2 ∨ e = 4 := by simpa using hmem
        have hl : d ≤ e := Nat.le_of_dvd (by omega) hdv
        omega)
    norm_num [Finset.sum_insert] at hb
    linarith [mul_le_mul_of_nonneg_left hr4 (sq_nonneg (n : ℚ))]
  by_cases h3 : q = 3
  · subst q
    rcases D.eq_empty_or_nonempty with hD | ⟨d, hD⟩
    · simp [hits, hD]
      linarith [sq_nonneg (n : ℚ)]
    have hdn := (he d hD).trans (hd d hD)
    have hb := omit_classes hn hd he {3}
      (fun e hmem => by
        obtain rfl := mem_singleton.mp hmem
        exact ⟨hdn, dvd_rfl⟩)
      (fun e hmem d hd' hdv => by
        obtain rfl := mem_singleton.mp hmem
        have hmin := hm d hd'
        have hl := Nat.le_of_dvd (by decide : 0 < 3) hdv
        omega)
    norm_num at hb
    linarith [sq_nonneg (n : ℚ)]
  have h4 : 4 ≤ q := by have := hp.two_le; omega
  have hb := hits_spacing (D := D) (k := 4) (pow_pos hn 2)
    (fun d h => by rw [sq]; exact dvd_mul_of_dvd_left (hd d h) _)
    (fun d h e h' => ⟨q, h4, he d h, he e h'⟩)
  have hc : 4 * ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast hb
  linarith [sq_nonneg (n : ℚ)]

/-- A local family with no common prime has two different prime divisors
in each member. -/
theorem two_factors {D : Finset ℕ} (hn : ∀ d ∈ D, 5 ≤ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e)
    (h : ¬∃ q, q.Prime ∧ ∀ d ∈ D, q ∣ d) (d : ℕ) (hd : d ∈ D) :
    ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ d ∧ s ∣ d := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by have := hn d hd; omega : d ≠ 1)
  have hh : ¬∀ e ∈ D, r ∣ e := fun t => h ⟨r, hr, t⟩
  push Not at hh
  obtain ⟨e, he, hre⟩ := hh
  obtain ⟨s, hs, hsd, hse⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc d hd e he)
  exact ⟨r, s, hr, hs, fun eq => hre (eq.symm ▸ hse), hrd, hsd⟩

theorem sufficient_mixed {n : ℕ} (hn : 0 < n)
    (h24 : 24 ∣ n ∨ (4 ∣ n ∧ 2 / 7 ≤ rate n)) (hr : 4 / 15 ≤ rate n)
    (mixed : ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ n) →
      (∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e) →
      (∀ d ∈ D, ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ d ∧ s ∣ d) →
      ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n) :
    LocalBound.{u,v} n := by
  intro A _ _ ha hA J _ H g P ht
  let D := indices H univ
  have hd (d : ℕ) (h : d ∈ D) : d ∣ n := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (H i).index_dvd_card.trans ha
  have hm (d : ℕ) (h : d ∈ D) : 5 ≤ d := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hA _ (ht i)
  have h68 : 6 ∈ D → 8 ∉ D := by
    intro h₆ h₈
    obtain ⟨i, _, hi⟩ := mem_image.mp h₆
    obtain ⟨j, _, hj⟩ := mem_image.mp h₈
    have hne : i ≠ j := by rintro rfl; omega
    exact no_six_eight hA hi hj (P.disjoint hne)
  by_cases h : ∃ q, q.Prime ∧ ∀ d ∈ D, q ∣ d
  · obtain ⟨_, hp, he⟩ := h
    exact common_bound hn h24 hr hd hm h68 hp he
  have hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e := by
    intro d h e h'
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h'
    by_cases hij : i = j
    · subst j
      exact Nat.not_coprime_of_dvd_of_dvd (Subgroup.one_lt_index_of_ne_top (ht i)) dvd_rfl dvd_rfl
    exact P.not_coprime hij
  exact mixed D hd hc (two_factors hm hc h)

end HerzogSchonheim
