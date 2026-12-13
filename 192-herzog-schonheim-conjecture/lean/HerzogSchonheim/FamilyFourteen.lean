module

public import HerzogSchonheim.Bands
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Common divisors for the partners of index fourteen -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {p : ℕ} (W : Family n p H g)
include W

omit [Finite G] in
private theorem broad_fourteen {b : ℕ} (hl : 30 ≤ b) (hb : b ∣ n)
    (h : ∀ j, b ∣ (H j).index ∨ Implies (theta n) (H j).index 14 ∨ Implies (theta n) (H j).index 21) :
    density (theta n) (indices H univ) id ≤ 6429/50000 := by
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
  have he := inv_anti₀ (by norm_num : (0:ℚ)<30) (show (30:ℚ) ≤ b by exact_mod_cast hl)
  linarith

theorem only_seven (hm : ∀ i, 14 ≤ (H i).index)
    (h : ∀ i, ¬p ∣ (H i).index → 7 ∣ (H i).index) : Price29 n H := by
  apply W.basic
  by_cases hh : ∃ i, (H i).index < 28
  · obtain ⟨k,hk⟩ := hh
    have he := W.extra (W.small_core (i := k) (by omega))
    have hu : OverlapCheck [14,21,49] [7,8,9,10,12,15,25] := by decide +kernel
    refine (W.toFifth.computed hu ?_).trans (by decide +kernel)
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_cases hp : p ∣ (H i).index
    · obtain ⟨b,hb,hbi⟩ := he i hp
      exact .inr ⟨b,hb,W.toFifth.move_divisor (hu.2.2.1 b hb) (W.order i) hp hbi⟩
    exact .inl (branch_sound (m := 14) (k := 3) (Q := [2,3,5,7]) (miss := [])
      (by decide : 0 < 7) (by decide +kernel) (W.toFifth.smooth (W.order i) hp) (hm i)
        (by simp) (W.posi i) (h i hp))
  push Not at hh
  refine (W.toFifth.computed (A := [28,35,42,49,63]) (B := [1]) (by decide +kernel) ?_).trans
    (by decide +kernel)
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  by_cases hp : p ∣ (H i).index
  · exact .inr ⟨1,by simp,W.toFifth.move_divisor (by decide) (W.order i) hp (one_dvd _)⟩
  exact .inl (branch_sound (m := 28) (k := 4) (Q := [2,3,5,7]) (miss := [])
    (by decide : 0 < 7) (by decide +kernel) (W.toFifth.smooth (W.order i) hp) (by have := hm i;have := hh i;omega)
      (by simp) (W.posi i) (h i hp))

theorem fourteen {i : ι} (hi : (H i).index = 14) (hm : ∀ j, 14 ≤ (H j).index) :
    Price29 n H := by
  obtain ⟨C,hC,hcore,hc,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 7) (by decide)
    (fun U h => lt_of_lt_of_le (by decide) (W.min U h)) hi
  by_cases hall : ∀ j, ¬p ∣ (H j).index → 7 ∣ (H j).index
  · exact W.only_seven hm hall
  push Not at hall
  obtain ⟨j,hpj,hj⟩ := hall
  have hd (k : ι) := (H k).index_dvd_card.trans W.div
  have hpr (k : ι) (h : ¬7 ∣ (H k).index) : 2 ∣ (H k).index ∧ C.index ∣ (H k).index := by
    have hik : i ≠ k := fun he => h (by rw [← he,hi];decide)
    refine ⟨?_,hdiv _ _ _ (W.part.disjoint hik) h⟩
    obtain ⟨q,hq,hqi,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime hik)
    rw [hi] at hqi
    have := Nat.le_of_dvd (by decide) hqi
    have := W.large
    rcases W.support (W.order k) q hq hqk with rfl | rfl | rfl | rfl | rfl <;> omega
  have h7 (k u : ι) (hpu : ¬p ∣ (H u).index) (hu : ¬7 ∣ (H u).index) (hk : 7 ∣ (H k).index) :
      Implies (theta n) (H k).index 14 ∨
      (3 ∣ (H u).index ∧ Implies (theta n) (H k).index 21) := by
    have hku : k ≠ u := fun h => hu (h ▸ hk)
    obtain ⟨q,hq,hqu,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime hku.symm)
    have hq7 : q ≠ 7 := fun h => hu (h ▸ hqu)
    have hh := ((Nat.coprime_primes hq (by decide : Nat.Prime 7)).mpr hq7).mul_dvd_of_dvd_of_dvd hqk hk
    have ht : Implies (theta n) (H k).index (q*7) :=
      fun x => pass_dvd (Nat.mul_pos hq.pos (by decide)) (by have := hm k;omega) hh x
    rcases W.support (W.order u) q hq hqu with rfl | rfl | rfl | rfl | rfl
    · exact .inl ht
    · exact .inr ⟨hqu,ht⟩
    · exact .inl (fun x hx => theta_implies n (b := 35) (by decide) (by decide) (by decide +kernel)
        x (ht x hx))
    · contradiction
    contradiction
  have finish (hp : density (theta n) (indices H univ) id ≤ 1441/10000)
      (hbig : C.index = 8 ∨ density (theta n) (indices H univ) id ≤ 6429/50000) : Price29 n H := by
    by_cases h : Mark (H i)
    · have hβ := W.witness h
      rw [hi] at hβ
      norm_num at hβ
      let S := univ.filter (fun k => Mark (H k))
      have hu : density (theta n) (indices H S) id ≤ 2/21 := by
        have ht : ∀ a ∈ [14,21], a ∣ 210^8 := by decide
        have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
        have he : density (theta n) [14,21].toFinset id = 2/21 :=
          (theta_table hs _ (fun a h => (ht _ h).trans W.pad) (by decide +kernel)).trans
            (by decide +kernel)
        rw [← he]
        apply avg_mono
        intro x
        apply flag_mono
        rintro ⟨d,hD,hx⟩
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hD
        rcases h7 k j hpj hj (mem_filter.mp hk).2.dvd with h | h
        · exact ⟨14,by decide,h x hx⟩
        exact ⟨21,by decide,h.2 x hx⟩
      exact W.toFifth.close hp hu hβ (beta H) (by decide +kernel)
    have hproj (k : ι) (hk : Mark (H k)) (t : ℕ) (ht : (H k).index = 7*t) :
        7 ∣ t ∨ (C.index ∣ t ∧ 2 ∣ t) := by
      have h11 : ¬11 ∣ (H i).normalCore.index := fun h =>
        W.absent 11 (by decide) (by decide) (by decide)
          (h.trans ((H i).normalCore.index_dvd_card.trans W.div))
      have hv := mark_small_projection W.min (.inr hi) h11 h hk ht
      have hh := project_disjoint (W.part.disjoint (show i ≠ k from fun e => h (e.symm ▸ hk)))
      by_cases h7 : 7 ∣ t
      · exact .inl h7
      have he := not_coprime_of_disjoint hh
      rw [hi] at he
      refine .inr ⟨(hdiv _ _ _ hh (fun e => h7 (e.trans hv))).trans hv,?_⟩
      by_contra hn
      exact he (((Nat.prime_two.coprime_iff_not_dvd.mpr hn).mul_left
        ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7)).coprime_dvd_right hv)
    rcases hbig with hc | hc
    · refine W.fourteen_fee hp ?_
      intro k hk t ht
      have hh := hproj k hk t ht
      rw [hc] at hh
      simp [ByList,or_and_right,exists_or]
      omega
    refine W.wide_fee hc ?_
    intro k hk t ht
    have := hproj k hk t ht
    simp [ByList,or_and_right,exists_or]
    omega
  have big (b : ℕ) (h : 30 ≤ b) (h0 : ∀ k, ¬7 ∣ (H k).index → b ∣ (H k).index) :
      Price29 n H := by
    have hu := W.broad_fourteen h ((h0 j hj).trans (hd j)) (by
      intro k
      by_cases hk : 7 ∣ (H k).index
      · exact .inr ((h7 k j hpj hj hk).imp_right And.right)
      exact .inl (h0 k hk))
    exact finish (hu.trans (by decide +kernel)) (.inr hu)
  by_cases hl : 30 ≤ C.index
  · exact big _ hl (fun k h => (hpr k h).2)
  have he : C.index = 8 ∨ C.index = 15 := by
    have := W.min _ hC
    have h11 : ¬11 ∣ C.index := fun h => W.absent 11 (by decide) (by decide) (by decide)
      (h.trans (C.index_dvd_card.trans W.div))
    have h29 : ¬29 ∣ C.index := fun h => by
      have := (by decide : Nat.Prime 29).dvd_factorial.mp
        (h.trans ((index_dvd_of_le hcore).trans (H i).index_normalCore_dvd_factorial_index))
      omega
    have hne : C.index ≠ 22 := fun e => h11 (by rw [e];decide)
    have hne' : C.index ≠ 29 := fun e => h29 (by rw [e])
    unfold Nat.ModEq at hc
    omega
  rcases he with he | he
  swap
  · refine big 30 (by decide) ?_
    intro k h
    obtain ⟨h2,h15⟩ := hpr k h
    rw [he] at h15
    omega
  apply finish _ (.inl he)
  have he8 (k : ι) (hk : ¬7 ∣ (H k).index) : 8 ∣ (H k).index := he ▸ (hpr k hk).2
  by_cases h3 : ∀ k, ¬p ∣ (H k).index → ¬7 ∣ (H k).index → 3 ∣ (H k).index
  · refine (W.toFifth.computed (A := [14,21,24]) (B := [8,14,21]) (by decide +kernel) ?_).trans
      (by decide +kernel)
    intro d hd
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    by_cases hk : 7 ∣ (H k).index
    · rcases h7 k j hpj hj hk with h | h
      · exact .inl ⟨14,by simp,h⟩
      exact .inl ⟨21,by simp,h.2⟩
    have hu := he8 k hk
    by_cases hpk : p ∣ (H k).index
    · exact .inr ⟨8,by simp,W.toFifth.move_divisor (by decide) (W.order k) hpk hu⟩
    have := h3 k hpk hk
    exact .inl ⟨24,by simp,fun x => pass_dvd (by decide) (W.posi _) (by omega) x⟩
  push Not at h3
  obtain ⟨u,hpu,hu,hu'⟩ := h3
  refine (W.toFifth.computed (A := [14,16,24]) (B := [8,14]) (by decide +kernel) ?_).trans
    (by decide +kernel)
  intro d hd
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  by_cases hk : 7 ∣ (H k).index
  · exact .inl ⟨14,by simp,(h7 k u hpu hu hk).resolve_right (fun h => hu' h.1)⟩
  have hh := he8 k hk
  by_cases hpk : p ∣ (H k).index
  · exact .inr ⟨8,by simp,W.toFifth.move_divisor (by decide) (W.order k) hpk hh⟩
  left
  refine branch_sound (m := 14) (k := 3) (Q := [2,3,5]) (miss := []) (by decide : 0 < 8)
    (by decide +kernel) ?_ (hm k) (by simp) (W.posi k) hh
  intro q hq h
  have hv := W.toFifth.smooth (W.order k) hpk q hq h
  have hq7 : q ≠ 7 := fun e => hk (e ▸ h)
  simpa [hq7] using hv

end HerzogSchonheim.Exponents.Family
