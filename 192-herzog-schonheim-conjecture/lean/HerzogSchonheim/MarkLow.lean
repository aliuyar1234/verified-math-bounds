module

public import HerzogSchonheim.MarkTail
import all HerzogSchonheim.MarkedDescent
public import HerzogSchonheim.ThetaValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Marked prices at seven, eight and nine -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ}

structure SevenData (n : ℕ) (H : ι → Subgroup G) (g : ι → G) : Prop where
  pos : 0 < n
  pad : 210^8 ∣ n
  div : Nat.card G ∣ n
  rate_eq : rate n = 8/35
  primes : ∀ q : ℕ, q.Prime → q ∣ n → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7
  min : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index
  part : IsPartition H g
  proper : ∀ i, H i ≠ ⊤

namespace SevenData
variable (W : SevenData n H g)
include W

omit [Finite G] in
theorem idx {d : ℕ} (h : d ∈ indices H univ) : d ∣ n ∧ 7 ≤ d := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨(H i).index_dvd_card.trans W.div,W.min _ (W.proper i)⟩

omit [Fintype ι] in
theorem pow_all {q k : ℕ} (hq : q.Prime) {i : ι} (hi : (H i).index = q^k) (j : ι) :
    q ∣ (H j).index := by
  by_cases e : i = j
  · subst j
    rw [hi]
    have := W.min _ (W.proper i)
    exact dvd_pow_self q (by intro h;rw [hi,h,pow_zero] at this;omega)
  obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime e)
  rw [hi] at hpi
  exact (Nat.prime_dvd_prime_iff_eq hp hq |>.mp (hp.dvd_of_dvd_pow hpi)) ▸ hpj

omit [Finite G] in
theorem calc_list (L : List ℕ) (ht : checkList L 1 = true)
    (hd : ∀ a ∈ L, a ∣ 210^8)
    (hc : ∀ d ∈ indices H univ, ∃ a ∈ L, Implies (theta n) d a) :
    density (theta n) (indices H univ) id ≤ valueList L 1 := by
  have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
  rw [← theta_table hs L (fun a h => (hd a h).trans W.pad) ht]
  apply avg_mono
  intro x
  apply flag_mono
  rintro ⟨d,h,hx⟩
  obtain ⟨a,ha,hh⟩ := hc d h
  exact ⟨a,List.mem_toFinset.mpr ha,hh x hx⟩

theorem affordable {b : ℕ} (hb : b ∣ 210^3)
    (hc : ∀ i, Mark (H i) → b ∣ (H i).index)
    (h : density (theta n) (indices H univ) id + 18/125 / b ≤ 6/35) :
    MarkPrice n H := by
  have he : b*210^5 ∣ n := (mul_dvd_mul_right hb (210^5)).trans W.pad
  have hh := marked_charge W.part W.min W.pos W.rate_eq W.div he (Nat.pos_of_dvd_of_pos hb
    (by decide)) hc
  unfold MarkPrice
  dsimp only
  rw [W.rate_eq]
  rw [div_eq_mul_inv (36/125:ℚ)] at hh
  rw [div_eq_mul_inv (18/125:ℚ)] at h
  linarith

theorem all_seven (h : ∀ i, 7 ∣ (H i).index) : MarkPrice n H := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.calc_list [7] (by decide +kernel) (by decide) (by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨7,by simp,fun x => pass_dvd (by decide) (by have := W.min _ (W.proper i);omega) (h i) x⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem nine {i : ι} (hi : (H i).index = 9) (ha : 7 ∣ (H i).normalCore.index) : MarkPrice n H := by
  have hh := W.pow_all Nat.prime_three (k := 2) hi
  refine W.affordable (b := 21) (by decide)
    (fun j hm => (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd (hh j) hm.dvd) ?_
  have hu := W.calc_list [9,21] (by decide +kernel) (by decide) (by
    intro d hd
    have hl := (W.idx hd).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    by_cases h : 7 ∣ (H j).index
    · exact ⟨21,by simp,fun x => pass_dvd (by decide) (by omega)
        ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd (hh j) h) x⟩
    refine ⟨9,by simp,fun x => pass_dvd (by decide) (by omega) ?_ x⟩
    by_cases he : i = j
    · rw [← he,hi]
    obtain ⟨a,ha',hd'⟩ := active_partner (by decide : Nat.Prime 7) ha (by omega) (by omega)
      (W.part.disjoint he) h
    rw [hi] at ha' hd'
    exact ((by decide : ∀ a ∈ Icc 1 (9-7), 9 ∣ (9:ℕ).choose a) _ ha').trans hd')
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem eight {i : ι} (hi : (H i).index = 8) (ha : 7 ∣ (H i).normalCore.index) : MarkPrice n H := by
  have hh := W.pow_all Nat.prime_two (k := 3) hi
  have hd (j : ι) (h : ¬7 ∣ (H j).index) : 8 ∣ (H j).index := by
    by_cases he : i = j
    · rw [← he,hi]
    obtain ⟨a,ha',hd'⟩ := active_partner (by decide : Nat.Prime 7) ha (by omega) (by omega)
      (W.part.disjoint he) h
    rw [hi] at ha' hd'
    simpa [show a = 1 by simpa using ha'] using hd'
  have h14 (j : ι) (h : 7 ∣ (H j).index) : 14 ∣ (H j).index :=
    (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd (hh j) h
  by_cases h : ∃ j, (H j).index = 14
  · obtain ⟨j,hj⟩ := h
    have he : i ≠ j := by intro h;subst j;omega
    have hmark := Mark.of_disjoint W.min hi hj (W.part.disjoint he)
    have hβ := mark_mass W.part W.min hmark
    rw [hj] at hβ
    have hv := W.calc_list [8,14] (by decide +kernel) (by decide) (by
      intro d hD
      have hl := (W.idx hD).2
      obtain ⟨k,_,rfl⟩ := mem_image.mp hD
      by_cases h : 7 ∣ (H k).index
      · exact ⟨14,by simp,fun x => pass_dvd (by decide) (by omega) (h14 k h) x⟩
      exact ⟨8,by simp,fun x => pass_dvd (by decide) (by omega) (hd k h) x⟩)
    let T := univ.filter fun k => Mark (H k)
    have hv' : density (theta n) (indices H T) id ≤ ((14:ℕ):ℚ)⁻¹ := by
      have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
      have hf := hs.2 _ ((by decide : 14 ∣ 210^8).trans W.pad)
      rw [← hf.2,← prob_pass hf.1]
      apply avg_mono
      intro x
      apply flag_mono
      rintro ⟨d,hD,hx⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hD
      exact pass_dvd (by decide) (by have := W.min _ (W.proper k);omega)
        (h14 _ (mem_filter.mp hk).2.dvd) x hx
    rw [show valueList [8,14] 1 = 5/28 by decide +kernel] at hv
    unfold MarkPrice
    dsimp only
    rw [W.rate_eq]
    unfold T at hv'
    norm_num at hβ hv'
    linarith
  push Not at h
  refine W.affordable (b := 14) (by decide) (fun j hm => h14 j hm.dvd) ?_
  have hu := W.calc_list [8,28,42,98] (by decide +kernel) (by decide) (by
    intro d hD
    have hl := (W.idx hD).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    by_cases h7 : 7 ∣ (H j).index
    swap
    · exact ⟨8,by simp,fun x => pass_dvd (by decide) (by omega) (hd j h7) x⟩
    obtain ⟨u,hu⟩ := h14 j h7
    have hn : u ≠ 1 := by intro e;rw [e,mul_one] at hu;exact h j hu
    obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
    have hh' : 14*q ∣ (H j).index := by rw [hu];exact mul_dvd_mul_left _ hqu
    have hqn : q ∣ n := ((dvd_mul_left _ _).trans hh').trans ((H j).index_dvd_card.trans W.div)
    have hs : ∃ a ∈ [8,28,42,98], Implies (theta n) (14*q) a := by
      rcases W.primes q hq hqn with rfl | rfl | rfl | rfl
      · exact ⟨28,by simp,fun _ => id⟩
      · exact ⟨42,by simp,fun _ => id⟩
      · exact ⟨28,by simp,theta_implies n (by decide) (by decide) (by decide +kernel)⟩
      exact ⟨98,by simp,fun _ => id⟩
    obtain ⟨a,ha,ht⟩ := hs
    exact ⟨a,ha,fun x hx => ht x (pass_dvd (Nat.mul_pos (by decide) hq.pos) (by omega) hh' x hx)⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

end SevenData
end HerzogSchonheim.Exponents
