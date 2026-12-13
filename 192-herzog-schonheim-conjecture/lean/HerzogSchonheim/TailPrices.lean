module

public import HerzogSchonheim.BroadTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Prices for the tail cases involving two or three -/

public section
namespace HerzogSchonheim.TailData
open Finset
variable {n m : ℕ} {D : Finset ℕ} (W : TailData n m)
include W

private theorem price (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    {k t : ℕ} (hk : k = 2 ∨ k = 3) (ht : t = 1 ∨ t = 3)
    (hu : ∀ d ∈ D, k ∣ d ∨ (t ∣ d ∧ doubleTail n d))
    (E : Finset ℕ) {r : ℕ} (hr : r ∣ n) {a : ℕ} (ha : a ≤ m)
    (he : ∀ e ∈ E, 0 < e ∧ e ∣ r ∧ k ∣ e)
    (hmiss : ∀ e ∈ E, a ≤ e → ∀ d ∈ D, ¬d ∣ e) :
    cost n D + rate n * ∑ e ∈ E, (e:ℚ)⁻¹ ≤
      (k:ℚ)⁻¹ + ((1 - (k:ℚ)⁻¹) * (1 - sparseRate (tailPrimes n))) / t := by
  have hc := cost_add W.pos hd (E := E) (fun e h => (he e h).2.1.trans hr)
    (fun e h d h' hd' => hmiss e h (ha.trans ((hm d h').trans
      (Nat.le_of_dvd (he e h).1 hd'))) d h' hd')
  have hk' : k ∣ 30^8 := by rcases hk with rfl | rfl <;> decide
  have ht' : t ∣ 30^8 := by rcases ht with rfl | rfl <;> decide
  exact hc.trans (doubleTail_cost W.pos (hk'.trans W.pad) hk (ht'.trans W.pad) ht
    (fun d h => (mem_union.mp h).elim (hu d) (fun h => Or.inl (he d h).2.2)))

theorem by_three (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    (hu : ∀ d ∈ D, 3 ∣ d ∨ doubleTail n d) : cost n D ≤ rate n := by
  have h := W.price hd hm (k := 3) (t := 1) (.inr rfl) (.inl rfl)
    (fun d hd => (hu d hd).imp_right fun h => ⟨one_dvd _,h⟩)
  rcases W.bands with ⟨he,h1,h2⟩ | ⟨he,_,h1,h2⟩ | ⟨he,h1,h2⟩
  · have hh := h {3,6,9,12} W.pad (a := 13) he.ge (by decide)
      (by have he' : ∀ e ∈ ({3,6,9,12} : Finset ℕ), e < 13 := by decide
          exact fun e h hl => False.elim ((he' e h).not_ge hl))
    norm_num [Finset.sum_insert] at hh
    linarith
  all_goals
    have hh := h {3,6,9,12,15,18} W.pad (a := 20) he.ge (by decide)
      (by have he' : ∀ e ∈ ({3,6,9,12,15,18} : Finset ℕ), e < 20 := by decide
          exact fun e h hl => False.elim ((he' e h).not_ge hl))
    norm_num [Finset.sum_insert] at hh
    linarith

private theorem even_short (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    (hu : ∀ d ∈ D, 2 ∣ d) : cost n D ≤ rate n := by
  have h (E : Finset ℕ) {a r : ℕ} (hr : r ∣ n) (ha : a ≤ m)
      (he : ∀ e ∈ E, 0 < e ∧ e ∣ r ∧ 2 ∣ e ∧ e < a) :
      cost n D + rate n * ∑ e ∈ E, (e:ℚ)⁻¹ ≤ 1/2 := by
    have hc := cost_add W.pos hd (E := E) (fun e h => (he e h).2.1.trans hr)
      (fun e h d h' hd' => (he e h).2.2.2.not_ge
        (ha.trans ((hm d h').trans (Nat.le_of_dvd (he e h).1 hd'))))
    have hb : cost n (D ∪ E) ≤ cost n {2} := cost_cover n
      (fun d h => ⟨2,mem_singleton_self _,(mem_union.mp h).elim (hu d)
        (fun h => (he d h).2.2.1)⟩)
    rw [cost_one W.pos (dvd_trans (by decide) W.pad)] at hb
    simpa only [Nat.cast_ofNat,one_div] using hc.trans hb
  rcases W.bands with ⟨he,h1,_⟩ | ⟨he,h7,h1,_⟩ | ⟨he,h1,_⟩
  · have hh := h {2,4,6,8,10,12} W.pad (a := 13) he.ge (by decide)
    norm_num [Finset.sum_insert] at hh
    linarith
  · have hr : 30^8*7 ∣ n :=
      (show Nat.Coprime (30^8) 7 by decide).mul_dvd_of_dvd_of_dvd W.pad h7
    have hh := h {2,4,6,8,10,12,14,16,18} hr (a := 20) he.ge (by decide)
    norm_num [Finset.sum_insert] at hh
    linarith
  · have hh := h {2,4,6,8,10,12,16,18} W.pad (a := 20) he.ge (by decide)
    norm_num [Finset.sum_insert] at hh
    linarith

theorem by_two (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e)
    (hu : ∀ d ∈ D, 2 ∣ d ∨ doubleTail n d) : cost n D ≤ rate n := by
  by_cases hall : ∀ d ∈ D, 2 ∣ d
  · exact W.even_short hd hm hall
  push Not at hall
  obtain ⟨s,hs,h2⟩ := hall
  have exclude (e : ℕ) (he : e ∣ 2^6) (d : ℕ) (h : d ∈ D) (hde : d ∣ e) : False :=
    hc d h s hs (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 6).coprime_dvd_left
      (hde.trans he))
  have h := W.price hd hm (k := 2) (t := 1) (.inl rfl) (.inl rfl)
    (fun d hd => (hu d hd).imp_right fun h => ⟨one_dvd _,h⟩)
  rcases W.bands with ⟨he,h1,h2'⟩ | ⟨he,h7,h1,h2'⟩ | ⟨he,h1,h2'⟩
  · have he' : ∀ e ∈ ({2,4,6,8,10,12,16} : Finset ℕ), 13 ≤ e → e ∣ 2^6 := by decide
    have hh := h {2,4,6,8,10,12,16} W.pad (a := 13) he.ge (by decide)
      (fun e h hl => exclude e (he' e h hl))
    norm_num [Finset.sum_insert] at hh
    linarith
  · have hr : 30^8*7 ∣ n :=
      (show Nat.Coprime (30^8) 7 by decide).mul_dvd_of_dvd_of_dvd W.pad h7
    by_cases h3 : ∀ d ∈ D, ¬2 ∣ d → 3 ∣ d
    · have hcov (d : ℕ) (hd : d ∈ D) : 2 ∣ d ∨ (3 ∣ d ∧ doubleTail n d) :=
        or_iff_not_imp_left.mpr fun h => ⟨h3 d hd h,(hu d hd).resolve_left h⟩
      have he' : ∀ e ∈ ({2,4,6,8,10,12,14,16,18,32,64} : Finset ℕ), 20 ≤ e → e ∣ 2^6 :=
        by decide
      have hh := W.price hd hm (k := 2) (t := 3) (.inl rfl) (.inr rfl) hcov
        {2,4,6,8,10,12,14,16,18,32,64} hr (a := 20) he.ge (by decide)
        (fun e h hl => exclude e (he' e h hl))
      norm_num [Finset.sum_insert] at hh
      linarith
    push Not at h3
    obtain ⟨a,ha,ha2,ha3⟩ := h3
    have he' : ∀ e ∈ ({2,4,6,8,10,12,14,16,18,24,32,36,48,54,64} : Finset ℕ),
        20 ≤ e → e ∣ 6^6 := by decide
    have hca : Nat.Coprime 6 a := (Nat.prime_two.coprime_iff_not_dvd.mpr ha2).mul_left
      (Nat.prime_three.coprime_iff_not_dvd.mpr ha3)
    have hh := h {2,4,6,8,10,12,14,16,18,24,32,36,48,54,64} hr (a := 20) he.ge (by decide)
      (fun e he hl d hd hde => hc d hd a ha
        ((hca.pow_left 6).coprime_dvd_left (hde.trans (he' e he hl))))
    norm_num [Finset.sum_insert] at hh
    linarith
  · have he' : ∀ e ∈ ({2,4,6,8,10,12,16,18} : Finset ℕ), e < 20 := by decide
    have hh := h {2,4,6,8,10,12,16,18} W.pad (a := 20) he.ge (by decide)
      (fun e h hl => False.elim ((he' e h).not_ge hl))
    norm_num [Finset.sum_insert] at hh
    linarith

end HerzogSchonheim.TailData
