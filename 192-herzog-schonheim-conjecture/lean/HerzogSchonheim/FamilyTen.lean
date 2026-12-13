module

public import HerzogSchonheim.ThirtySixPrice
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The ten-point action missing seven -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {p : ℕ} (W : Family n p H g)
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
    density (theta n) (indices H univ) id ≤ 1457/10000 := by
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

omit W in
private theorem numerals {b : ℕ} (hb : b ∣ Nat.factorial 10) (h7 : ¬7 ∣ b)
    (hc : b ≡ 1 [MOD 5]) (hl : 7 ≤ b) : 16 ∣ b ∨ 36 ∣ b ∨ 81 ∣ b := by
  have h5 : ¬5 ∣ b := by unfold Nat.ModEq at hc;omega
  have hh : Nat.Coprime b (5^2*7) :=
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).pow_left 2).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7)).symm
  have hd : b ∣ 2^8*3^4 := hh.dvd_of_dvd_mul_left hb
  obtain ⟨x,y,hx,hy,e⟩ := Nat.dvd_mul.mp hd
  obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨v,hv,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
  subst b
  exact (by decide +kernel : ∀ i ∈ range 9, ∀ j ∈ range 5, 2^i*3^j ≡ 1 [MOD 5] →
    7 ≤ 2^i*3^j → 16 ∣ 2^i*3^j ∨ 36 ∣ 2^i*3^j ∨ 81 ∣ 2^i*3^j) _
      (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hc hl

theorem inactive_ten {i : ι} (hi : (H i).index = 10) (h7 : ¬7 ∣ (H i).normalCore.index) :
    Price29 n H := by
  obtain ⟨C,hC,hk,hc,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 5) (by decide)
    (fun U h => lt_of_lt_of_le (by decide) (W.min U h)) hi
  have hu := (H i).index_normalCore_dvd_factorial_index
  rw [hi] at hu
  have h5d (j : ι) (h : 5 ∣ (H j).index) :
      10 ∣ (H j).index ∨ 15 ∣ (H j).index ∨ 25 ∣ (H j).index := by
    by_cases hj : i = j
    · rw [← hj,hi];decide
    let B := H j ⊔ (H i).normalCore
    have hh := project_disjoint (W.part.disjoint hj)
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
    hdiv _ _ _ (W.part.disjoint (show i ≠ j from fun he => h (by rw [← he,hi];decide))) h
  have ht (j : ι) (t : ℕ) (ht : (H j).index = 7*t) (h : 5 ∣ (H j).index) :
      10 ∣ t ∨ 15 ∣ t ∨ 25 ∣ t := by
    have := h5d j h
    omega
  by_cases hl : 81 ≤ C.index
  · have hh := W.broad_ten hl (C.index_dvd_card.trans W.div) (by
      intro j
      by_cases hh : 5 ∣ (H j).index
      · exact .inr (h5 j hh)
      exact .inl (hd j hh))
    have nd := index_dvd_of_le hk
    have he := numerals (nd.trans hu) (fun h => h7 (h.trans nd)) hc (W.min _ hC)
    rcases he with he | he | he
    · refine W.charged (show Charge [10,15,25,16] {10,15,16,20,25,30,32,40,45,48,50,60} 61
        (1457/10000) from by decide +kernel) hh ?_
      intro j _ t h
      simp [ByList,or_and_right,exists_or]
      by_cases h5 : 5 ∣ (H j).index
      · have := ht j t h h5;omega
      have := he.trans (hd j h5);omega
    · refine W.ten36_fee (hh.trans (by decide +kernel)) ?_
      intro j _ t h
      simp [ByList,or_and_right,exists_or]
      by_cases h5 : 5 ∣ (H j).index
      · have := ht j t h h5;omega
      have := he.trans (hd j h5);omega
    refine W.charged ten81_charge (hh.trans (by decide +kernel)) ?_
    intro j _ t h
    simp [ByList,or_and_right,exists_or]
    by_cases h5 : 5 ∣ (H j).index
    · have := ht j t h h5;omega
    have := he.trans (hd j h5);omega
  have hc' : C.index = 16 ∨ C.index = 36 := by
    have he := index_dvd_of_le hk
    have ht : ∀ b ∈ Ico 7 81, b ∣ Nat.factorial 10 → b ≡ 1 [MOD 5] → ¬7 ∣ b →
        b = 16 ∨ b = 36 := by decide +kernel
    exact ht _ (mem_Ico.mpr ⟨W.min _ hC,by omega⟩) (he.trans hu) hc (fun h => h7 (h.trans he))
  rcases hc' with he | he
  swap
  · refine W.ten36_fee ?_ ?_
    swap
    · intro j _ t ht
      simp [ByList,or_and_right,exists_or]
      by_cases h : 5 ∣ (H j).index
      · have := h5d j h
        omega
      have hh := hd j h
      rw [he] at hh
      omega
    have hh := W.calc_list [10,15,36] (by decide +kernel) (by decide) (by
      intro j
      have hp := W.lower j
      by_cases h : 5 ∣ (H j).index
      · exact (h5 _ h).elim (fun h => ⟨10,by simp,h⟩) (fun h => ⟨15,by simp,h⟩)
      exact ⟨36,by simp,fun x => pass_dvd (by decide) (by omega) (he ▸ hd _ h) x⟩)
    exact hh.trans (by decide +kernel)
  have move {d r : ℕ} (h : d ∣ n) (hp : p ∣ d) (hr : r ∣ 210^8) (hh : r ∣ d) :=
    W.toFifth.move_divisor hr h hp hh
  by_cases hev : ∀ j, ¬p ∣ (H j).index → ¬7 ∣ (H j).index → 2 ∣ (H j).index
  · refine W.charged ten16_charge ?_ ?_
    swap
    · intro j _ t h
      simp [ByList,or_and_right,exists_or]
      by_cases h5 : 5 ∣ (H j).index
      · have := ht j t h h5;omega
      have hh := hd j h5
      rw [he] at hh
      omega
    refine (W.toFifth.computed (A := [10,16,105]) (B := [10,15,16]) (by decide +kernel) ?_).trans
      (by decide +kernel)
    intro d hD
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    by_cases h : 5 ∣ (H j).index
    · by_cases h2 : 2 ∣ (H j).index
      · exact .inl ⟨10,by simp,fun x => pass_dvd (by decide) (W.posi _) (by omega) x⟩
      by_cases h7j : 7 ∣ (H j).index
      · rcases h5d j h with h | h | h
        · omega
        · exact .inl ⟨105,by simp,fun x => pass_dvd (by decide) (W.posi _) (by omega) x⟩
        exact .inl ⟨10,by simp,fun x hx => theta_implies n (b := 25) (by decide)
          (by decide) (by decide +kernel) x (pass_dvd (by decide) (W.posi _) h x hx)⟩
      have hpp : p ∣ (H j).index := by_contradiction fun e => h2 (hev j e h7j)
      rcases h5d j h with h | h | h
      · omega
      · exact .inr ⟨15,by simp,move (W.order j) hpp (by decide) h⟩
      exact .inl ⟨10,by simp,fun x hx => theta_implies n (b := 25) (by decide)
        (by decide) (by decide +kernel) x (pass_dvd (by decide) (W.posi _) h x hx)⟩
    exact .inl ⟨16,by simp,fun x => pass_dvd (by decide) (W.posi _) (he ▸ hd _ h) x⟩
  push Not at hev
  obtain ⟨k,hpk,h7k,hk⟩ := hev
  have h48 (j : ι) (h : ¬5 ∣ (H j).index) : 48 ∣ (H j).index := by
    have h16 : 16 ∣ (H j).index := he ▸ hd _ h
    obtain ⟨q,hq,hqj,hqk⟩ := W.shared (j := j) (k := k)
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | contradiction | omega
  refine W.charged ten48_charge ?_ ?_
  · refine (W.calc_list [10,15,48] (by decide +kernel) (by decide) ?_).trans (by decide +kernel)
    intro j
    by_cases h : 5 ∣ (H j).index
    · exact (h5 _ h).elim (fun h => ⟨10,by simp,h⟩) (fun h => ⟨15,by simp,h⟩)
    exact ⟨48,by simp,fun x => pass_dvd (by decide) (W.posi _) (h48 _ h) x⟩
  intro j _ t h
  simp [ByList,or_and_right,exists_or]
  by_cases h5 : 5 ∣ (H j).index
  · have := ht j t h h5;omega
  have := h48 j h5;omega

end HerzogSchonheim.Exponents.Family
