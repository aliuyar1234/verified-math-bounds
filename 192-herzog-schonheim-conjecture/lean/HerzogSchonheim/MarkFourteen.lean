module

public import HerzogSchonheim.MarkTen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The common divisor of the indices prime to seven at degree fourteen -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

private theorem broad_fourteen {b : ℕ} (hl : 20 ≤ b) (hb : b ∣ n)
    (h : ∀ j, b ∣ (H j).index ∨ Implies (theta n) (H j).index 14 ∨ Implies (theta n) (H j).index 21) :
    MarkPrice n H := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
  let T := [14,21].toFinset
  have hh : density (theta n) (indices H univ) id ≤ density (theta n) T id + (b:ℚ)⁻¹ := by
    have hc := hs.2 _ hb
    rw [← hc.2,← prob_pass hc.1,density,density,← avg_add]
    apply avg_mono
    intro x
    have hu : (∃ i ∈ indices H univ, Pass (theta n) (id i) x) →
        (∃ i ∈ T, Pass (theta n) (id i) x) ∨ Pass (theta n) b x := by
      rintro ⟨i,hi,hx⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rcases h j with hv | hv | hv
      · exact .inr (pass_dvd (by omega) (by have := W.min _ (W.proper j);omega) hv x hx)
      · exact .inl ⟨14,by decide,hv x hx⟩
      exact .inl ⟨21,by decide,hv x hx⟩
    refine (flag_mono hu).trans ?_
    generalize (∃ i ∈ T, Pass (theta n) (id i) x) = H
    generalize (Pass (theta n) b x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  have hv : density (theta n) T id = 2/21 := by
    have ht : ∀ a ∈ [14,21], a ∣ 210^8 := by decide
    exact (theta_table hs _ (fun a h => (ht _ h).trans W.pad) (by decide +kernel)).trans
      (by decide +kernel)
  have he := inv_anti₀ (by norm_num : (0:ℚ)<20) (show (20:ℚ) ≤ b by exact_mod_cast hl)
  linarith

theorem fourteen {i : ι} (hi : (H i).index = 14) (hm : ∀ j, 14 ≤ (H j).index) :
    MarkPrice n H := by
  obtain ⟨C,hC,_,hc,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 7) (by decide)
    (fun U h => lt_of_lt_of_le (by decide) (W.min U h)) hi
  by_cases hall : ∀ j, 7 ∣ (H j).index
  · exact W.all_seven hall
  push Not at hall
  obtain ⟨j,hj⟩ := hall
  have hd (k : ι) := (H k).index_dvd_card.trans W.div
  have hpr (k : ι) (h : ¬7 ∣ (H k).index) : 2 ∣ (H k).index ∧ C.index ∣ (H k).index := by
    have hik : i ≠ k := fun he => h (by rw [← he,hi];decide)
    refine ⟨?_,hdiv _ _ _ (W.part.disjoint hik) h⟩
    obtain ⟨q,hq,hqi,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime hik)
    rw [hi] at hqi
    rcases W.primes q hq (hqk.trans (hd k)) with rfl | rfl | rfl | rfl <;> omega
  have h7 (k u : ι) (hu : ¬7 ∣ (H u).index) (hk : 7 ∣ (H k).index) :
      Implies (theta n) (H k).index 14 ∨
      (3 ∣ (H u).index ∧ Implies (theta n) (H k).index 21) := by
    have hku : k ≠ u := fun h => hu (h ▸ hk)
    obtain ⟨q,hq,hqu,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime hku.symm)
    have hq7 : q ≠ 7 := fun h => hu (h ▸ hqu)
    have hh := ((Nat.coprime_primes hq (by decide : Nat.Prime 7)).mpr hq7).mul_dvd_of_dvd_of_dvd hqk hk
    have ht : Implies (theta n) (H k).index (q*7) :=
      fun x => pass_dvd (Nat.mul_pos hq.pos (by decide)) (by have := hm k;omega) hh x
    rcases W.primes q hq (hqu.trans (hd u)) with rfl | rfl | rfl | rfl
    · exact .inl ht
    · exact .inr ⟨hqu,ht⟩
    · exact .inl (fun x hx => theta_implies n (b := 35) (by decide) (by decide) (by decide +kernel)
        x (ht x hx))
    contradiction
  have big (b : ℕ) (h : 20 ≤ b) (h0 : ∀ k, ¬7 ∣ (H k).index → b ∣ (H k).index) :
      MarkPrice n H := by
    refine W.broad_fourteen h ((h0 j hj).trans (hd j)) ?_
    intro k
    by_cases hk : 7 ∣ (H k).index
    · exact .inr ((h7 k j hj hk).imp_right And.right)
    exact .inl (h0 k hk)
  by_cases hl : 20 ≤ C.index
  · exact big _ hl (fun k h => (hpr k h).2)
  have he : C.index = 8 ∨ C.index = 15 := by
    have := W.min _ hC
    unfold Nat.ModEq at hc
    omega
  rcases he with he | he
  swap
  · refine big 30 (by decide) ?_
    intro k h
    obtain ⟨h2,h15⟩ := hpr k h
    rw [he] at h15
    omega
  by_cases h3 : ∀ k, ¬7 ∣ (H k).index → 3 ∣ (H k).index
  · refine big 24 (by decide) ?_
    intro k h
    have h8 := (hpr k h).2
    rw [he] at h8
    have := h3 k h
    omega
  push Not at h3
  obtain ⟨u,hu,hu'⟩ := h3
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hv := W.calc_list [14,16,24] (by decide +kernel) (by decide) (by
    intro d h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    by_cases hk : 7 ∣ (H k).index
    · exact ⟨14,by simp,(h7 k u hu hk).resolve_right (fun h => hu' h.1)⟩
    have h8 := (hpr k hk).2
    rw [he] at h8
    obtain ⟨t,ht⟩ := h8
    have ht' : t ≠ 1 := by have := hm k;omega
    obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht'
    have hq' : 8*q ∣ (H k).index := by rw [ht];exact mul_dvd_mul_left _ hqt
    have hqk : q ∣ (H k).index := (dvd_mul_left _ _).trans hq'
    have hq'' : Implies (theta n) (H k).index (8*q) :=
      fun x => pass_dvd (Nat.mul_pos (by decide) hq.pos) (by have := hm k;omega) hq' x
    rcases W.primes q hq (hqk.trans (hd k)) with rfl | rfl | rfl | rfl
    · exact ⟨16,by simp,hq''⟩
    · exact ⟨24,by simp,hq''⟩
    · exact ⟨16,by simp,fun x hx => theta_implies n (b := 40) (by decide) (by decide)
        (by decide +kernel) x (hq'' x hx)⟩
    contradiction)
  exact (add_le_add_left hv _).trans (by decide +kernel)

end HerzogSchonheim.Exponents.SevenData
