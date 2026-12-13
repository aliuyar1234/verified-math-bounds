module

public import HerzogSchonheim.TwinSplit
import all HerzogSchonheim.InactiveTen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The ten-point action with two extra prime divisors -/

public section
namespace HerzogSchonheim.Exponents.Twin
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n a b : ℕ} (W : Twin n a b (indices H univ))
include W

omit [Finite G] in
private theorem broad_ten {b : ℕ} (hl : 36 ≤ b) (hb : b ∣ n)
    (h : ∀ j, b ∣ (H j).index ∨ Implies (theta n) (H j).index 10 ∨ Implies (theta n) (H j).index 15) :
    density (theta n) (indices H univ) id ≤ 24/143 := by
  have hs := (theta_scheme W.pos ((by decide : 10 ∣ 30^8).trans W.pad)).1
  let T := [10,15].toFinset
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
      · exact .inr (pass_dvd (by omega) (W.positive (mem_image.mpr ⟨j,mem_univ _,rfl⟩)) hv x hx)
      · exact .inl ⟨10,by decide,hv x hx⟩
      exact .inl ⟨15,by decide,hv x hx⟩
    refine (flag_mono hu).trans ?_
    generalize (∃ i ∈ T, Pass (theta n) (id i) x) = H
    generalize (Pass (theta n) b x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  have hv : density (theta n) T id = 2/15 := by
    have ht : ∀ a ∈ [10,15], a ∣ 30^8 := by decide
    exact (theta_table hs _ (fun a h => (ht _ h).trans W.pad) (by decide +kernel)).trans
      (by decide +kernel)
  have he := inv_anti₀ (by norm_num : (0:ℚ)<36) (show (36:ℚ) ≤ b by exact_mod_cast hl)
  linarith


set_option maxHeartbeats 1500000 in
theorem ten (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hdivG : Nat.card G ∣ n) (P : IsPartition H g) {i : ι} (hi : (H i).index = 10) :
    density (theta n) (indices H univ) id ≤ 24/143 := by
  have h7 : ¬7 ∣ (H i).normalCore.index := fun h =>
    W.no_seven (h.trans ((H i).normalCore.index_dvd_card.trans hdivG))
  obtain ⟨C,hC,hk,hc,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 5) (by decide)
    (fun U h => lt_of_lt_of_le (by decide) (hG U h)) hi
  have hu := (H i).index_normalCore_dvd_factorial_index
  rw [hi] at hu
  have h5 (j : ι) (h : 5 ∣ (H j).index) :
      10 ∣ (H j).index ∨ 15 ∣ (H j).index ∨ 25 ∣ (H j).index := by
    by_cases hj : i = j
    · rw [← hj,hi];exact .inl dvd_rfl
    let B := H j ⊔ (H i).normalCore
    have hh := project_disjoint (P.disjoint hj)
    have hB : B ≠ ⊤ := by
      intro ht
      exact Set.disjoint_left.mp hh (mem_own H g i)
        (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
    have hd : B.index ∣ (H i).normalCore.index := index_dvd_of_le le_sup_right
    exact SevenData.ten_factors (hG _ hB) (index_dvd_of_le le_sup_left) h (hd.trans hu)
      (fun h => h7 (h.trans hd))

  have hd (j : ι) (h : ¬5 ∣ (H j).index) : C.index ∣ (H j).index :=
    hdiv _ _ _ (P.disjoint (show i ≠ j from fun he => h (by rw [← he,hi];decide))) h
  by_cases hl : 36 ≤ C.index
  · apply W.broad_ten hl (C.index_dvd_card.trans hdivG)
    intro j
    by_cases h : 5 ∣ (H j).index
    swap
    · exact .inl (hd j h)
    have hp : 0 < (H j).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    right
    rcases h5 j h with hh | hh | hh
    · exact .inl (fun x => pass_dvd (by decide) hp hh x)
    · exact .inr (fun x => pass_dvd (by decide) hp hh x)
    exact .inl (fun x hx => theta_implies n (b := 25) (by decide) (by decide)
      (by decide +kernel) x (pass_dvd (by decide) hp hh x hx))
  have he : C.index = 16 := by
    have hu' := index_dvd_of_le hk
    have ht : ∀ k ∈ Ico 7 36, k ∣ Nat.factorial 10 → k ≡ 1 [MOD 5] → ¬7 ∣ k →
        k = 16 := by decide +kernel
    exact ht _ (mem_Ico.mpr ⟨hG _ hC,by omega⟩) (hu'.trans hu) hc (fun h => h7 (h.trans hu'))
  have hm (d : ℕ) (h : d ∈ indices H univ) : 1 ≤ d := W.positive h
  by_cases hev : ∀ j, 2 ∣ (H j).index
  · have hh (d : ℕ) (h : d ∈ indices H univ) : ByList [10,16] d := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      by_cases h : 5 ∣ (H j).index
      · exact ⟨10,by simp,by have := hev j;omega⟩
      exact ⟨16,by simp,he ▸ hd _ h⟩
    exact W.small (by decide +kernel : SmallCheck 1 [10,16] [10,16] [10,16]) hm
      (fun d h _ => hh d h) hh
  push Not at hev
  obtain ⟨k,hk⟩ := hev
  apply W.small (by decide +kernel :
    SmallCheck 1 [10,15,25,48] [10,15,48] [10,15,25,16]) hm
  · intro d h hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    simp [ByList,or_and_right,exists_or]
    by_cases h : 5 ∣ (H j).index
    · have := h5 j h;omega
    have h16 : 16 ∣ (H j).index := he ▸ hd _ h
    obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair _
      (mem_image.mpr ⟨j,mem_univ _,rfl⟩) _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
    rcases hs _ hq hqj with rfl | rfl | rfl <;> omega
  intro d h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  by_cases h : 5 ∣ (H j).index
  · have := h5 j h
    simp [ByList,or_and_right,exists_or]
    omega
  exact ⟨16,by simp,he ▸ hd _ h⟩

end HerzogSchonheim.Exponents.Twin
