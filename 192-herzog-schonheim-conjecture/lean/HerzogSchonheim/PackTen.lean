module

public import HerzogSchonheim.PackRow
public import HerzogSchonheim.PackCharge
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The ten-point action missing seven -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit W in
private theorem ten_factors {k d : ℕ} (h : 7 ≤ k) (hk : k ∣ d) (hd : 5 ∣ d)
    (hu : k ∣ Nat.factorial 10) (h7 : ¬7 ∣ k) : 10 ∣ d ∨ 15 ∣ d ∨ 25 ∣ d := by
  by_cases h2 : 2 ∣ k
  · have := h2.trans hk;omega
  by_cases h3 : 3 ∣ k
  · have := h3.trans hk;omega
  have hc : Nat.Coprime k (2^8*3^4*7) :=
    (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 8).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 4) |>.mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7)).symm
  have h25 : k ∣ 25 := hc.dvd_of_dvd_mul_left hu
  have he := (by decide : ∀ a ∈ Icc 7 25, a ∣ 25 → a = 25) _
    (mem_Icc.mpr ⟨h,Nat.le_of_dvd (by decide) h25⟩) h25
  exact .inr (.inr (he ▸ hk))


omit [Finite G] in
private theorem broad_ten {b : ℕ} (hl : 81 ≤ b) (hb : b ∣ n)
    (h : ∀ j, b ∣ (H j).index ∨ Implies (theta n) (H j).index 10 ∨ Implies (theta n) (H j).index 15) :
    density (theta n) (indices H univ) id ≤ 59/405 := by
  have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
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
      · exact .inr (pass_dvd (by omega) (by have := W.min _ (W.proper j);omega) hv x hx)
      · exact .inl ⟨10,by decide,hv x hx⟩
      exact .inl ⟨15,by decide,hv x hx⟩
    refine (flag_mono hu).trans ?_
    generalize (∃ i ∈ T, Pass (theta n) (id i) x) = H
    generalize (Pass (theta n) b x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  have hv : density (theta n) T id = 2/15 := by
    have ht : ∀ a ∈ [10,15], a ∣ 210^8 := by decide
    exact (theta_table hs _ (fun a h => (ht _ h).trans W.pad) (by decide +kernel)).trans
      (by decide +kernel)
  have he := inv_anti₀ (by norm_num : (0:ℚ)<81) (show (81:ℚ) ≤ b by exact_mod_cast hl)
  linarith

theorem inactive_ten {i : ι} (hi : (H i).index = 10) (h7 : ¬7 ∣ (H i).normalCore.index) :
    Margin n H β := by
  obtain ⟨C,hC,hk,hc,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 5) (by decide)
    (fun U h => lt_of_lt_of_le (by decide) (W.min U h)) hi
  have hu := (H i).index_normalCore_dvd_factorial_index
  rw [hi] at hu
  have h5d (j : ι) (h : 5 ∣ (H j).index) :
      10 ∣ (H j).index ∨ 15 ∣ (H j).index ∨ 25 ∣ (H j).index := by
    by_cases hj : i = j
    · rw [← hj,hi];decide
    let B := H j ⊔ (H i).normalCore
    have hh := project_disjoint (W.disjoint hj)
    have hB : B ≠ ⊤ := by
      intro ht
      exact Set.disjoint_left.mp hh (mem_own H g i)
        (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
    have hd : B.index ∣ (H i).normalCore.index := index_dvd_of_le le_sup_right
    exact ten_factors (W.min _ hB) (index_dvd_of_le le_sup_left) h (hd.trans hu)
      (fun h => h7 (h.trans hd))
  have h5 (j : ι) (h : 5 ∣ (H j).index) :
      Implies (theta n) (H j).index 10 ∨ Implies (theta n) (H j).index 15 := by
    have hp : 0 < (H j).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    rcases h5d j h with hh | hh | hh
    · exact .inl (fun x => pass_dvd (by decide) hp hh x)
    · exact .inr (fun x => pass_dvd (by decide) hp hh x)
    exact .inl (fun x hx => theta_implies n (b := 25) (by decide) (by decide)
      (by decide +kernel) x (pass_dvd (by decide) hp hh x hx))
  have hd (j : ι) (h : ¬5 ∣ (H j).index) : C.index ∣ (H j).index :=
    hdiv _ _ _ (W.disjoint (show i ≠ j from fun he => h (by rw [← he,hi];decide))) h
  by_cases hl : 81 ≤ C.index
  · refine W.charged smooth_charge ?_ (fun j _ => W.smooth_seven (fun hu => h7 (hu i)) j)
    apply W.broad_ten hl (C.index_dvd_card.trans W.div)
    intro j
    by_cases hh : 5 ∣ (H j).index
    · exact .inr (h5 j hh)
    exact .inl (hd j hh)
  have hc' : C.index = 16 ∨ C.index = 36 := by
    have he := index_dvd_of_le hk
    have ht : ∀ b ∈ Ico 7 81, b ∣ Nat.factorial 10 → b ≡ 1 [MOD 5] → ¬7 ∣ b →
        b = 16 ∨ b = 36 := by decide +kernel
    exact ht _ (mem_Ico.mpr ⟨W.min _ hC,by omega⟩) (he.trans hu) hc (fun h => h7 (h.trans he))
  refine W.charged ten_charge ?_ ?_
  swap
  · intro j _ t ht
    simp [ByList,or_and_right,exists_or]
    by_cases h : 5 ∣ (H j).index
    · have := h5d j h
      omega
    have := hd j h
    rcases hc' with he | he <;> rw [he] at this <;> omega
  rcases hc' with he | he
  swap
  · have hh := W.calc_list [10,15,36] (by decide +kernel) (by decide) (by
      intro d hD
      have hp := (W.idx hD).2
      obtain ⟨j,_,rfl⟩ := mem_image.mp hD
      by_cases h : 5 ∣ (H j).index
      · exact (h5 _ h).elim (fun h => ⟨10,by simp,h⟩) (fun h => ⟨15,by simp,h⟩)
      exact ⟨36,by simp,fun x => pass_dvd (by decide) (by omega) (he ▸ hd _ h) x⟩)
    exact hh.trans (by decide +kernel)
  by_cases hev : ∀ j, 2 ∣ (H j).index
  · have hh := W.calc_list [10,16] (by decide +kernel) (by decide) (by
      intro d hD
      have hp := (W.idx hD).2
      obtain ⟨j,_,rfl⟩ := mem_image.mp hD
      by_cases h : 5 ∣ (H j).index
      · exact ⟨10,by simp,fun x => pass_dvd (by decide) (by omega)
          ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd (hev _) h) x⟩
      exact ⟨16,by simp,fun x => pass_dvd (by decide) (by omega) (he ▸ hd _ h) x⟩)
    exact hh.trans (by decide +kernel)
  push Not at hev
  obtain ⟨k,hk⟩ := hev
  have hh := W.calc_list [10,15,48,112] (by decide +kernel) (by decide) (by
    intro d hD
    have hp := (W.idx hD).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    by_cases h : 5 ∣ (H j).index
    · exact (h5 _ h).elim (fun h => ⟨10,by simp,h⟩) (fun h => ⟨15,by simp,h⟩)
    have h16 : 16 ∣ (H j).index := he ▸ hd _ h
    have hjk : j ≠ k := fun e => hk (e ▸ (dvd_trans (by decide : 2 ∣ 16) h16))
    obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.not_coprime hjk)
    rcases W.primes q hq hqj with rfl | rfl | rfl | rfl
    · contradiction
    · exact ⟨48,by simp,fun x => pass_dvd (by decide) (by omega) (by omega) x⟩
    · contradiction
    exact ⟨112,by simp,fun x => pass_dvd (by decide) (by omega) (by omega) x⟩)
  exact hh.trans (by decide +kernel)

end HerzogSchonheim.Exponents.Pack
