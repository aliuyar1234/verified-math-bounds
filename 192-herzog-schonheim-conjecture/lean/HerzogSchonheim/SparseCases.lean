module

public import HerzogSchonheim.ThreePrimes
public import HerzogSchonheim.Supports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Extending the result to five primes when three is absent -/

public section
namespace HerzogSchonheim
open Finset
universe u v

private def Band (S : Finset ℕ) (a b : ℚ) : Prop :=
  a ≤ emptyRate S ∧ b ≤ sparseRate S

private theorem band_insert {S : Finset ℕ} {a b : ℚ} (h : Band S a b)
    {p m : ℕ} (hm : m ∉ S) (hp : 1 ≤ p) (hpm : p ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Band (insert m S) ((1 - (p : ℚ)⁻¹) * a)
      ((1 - (p : ℚ)⁻¹) * b + (p : ℚ)⁻¹ * a) := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hpm' : (p : ℚ) ≤ m := by exact_mod_cast hpm
  have hi := inv_anti₀ (lt_of_lt_of_le zero_lt_one hp') hpm'
  have hn := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp'.trans hpm'))
  constructor
  · rw [show emptyRate (insert m S) = (1 - (m : ℚ)⁻¹) * emptyRate S from prod_insert hm]
    exact mul_le_mul (sub_le_sub_left hi _) h.1 ha hn
  · rw [sparse_insert hm]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h.2 hn)
      (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ (m : ℚ)⁻¹)))
    linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hab)]

private def Floor (p k : ℕ) (a b : ℚ) : Prop :=
  ∀ s : Finset ℕ, s.card ≤ k → (∀ q ∈ s, q.Prime ∧ p ≤ q) → Band s a b

private theorem floor_zero (p : ℕ) : Floor p 0 1 1 := by
  intro s h _
  simp [Band, sparseRate, emptyRate, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]

private theorem floor_step {p q k : ℕ} {a b a' b' : ℚ} (h : Floor q k a b)
    (hp : 1 ≤ p) (hgap : ∀ t ∈ Ioo p q, ¬Nat.Prime t)
    (ha : 0 ≤ a) (hab : a ≤ b) (ha' : a' ≤ 1) (hb' : b' ≤ 1)
    (hc : a' = (1 - (p : ℚ)⁻¹) * a)
    (hd : b' = (1 - (p : ℚ)⁻¹) * b + (p : ℚ)⁻¹ * a) :
    Floor p (k + 1) a' b' := by
  intro s hsize hs
  rcases s.eq_empty_or_nonempty with h0 | h0
  · simpa [Band, h0, emptyRate, sparseRate] using And.intro ha' hb'
  let m := s.min' h0
  have hm : m ∈ s := min'_mem s h0
  have hpm := (hs m hm).2
  have hnext (x : ℕ) (hx : x ∈ s.erase m) : x.Prime ∧ q ≤ x := by
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    refine ⟨(hs x hx').1, le_of_not_gt fun hlt => ?_⟩
    exact hgap x (mem_Ioo.mpr ⟨hpm.trans_lt (lt_of_le_of_ne (min'_le _ _ hx') hne.symm), hlt⟩)
      (hs x hx').1
  have hlow := h (s.erase m) (by rw [card_erase_of_mem hm]; omega) hnext
  simpa only [hc, hd, insert_erase hm] using band_insert hlow (notMem_erase m s) hp hpm ha hab

private theorem floor11 : Floor 11 2 (120 / 143) (142 / 143) := by
  have h : Floor 13 1 (12 / 13) 1 := by
    apply floor_step (floor_zero 14) <;> first | decide | norm_num
  apply floor_step h <;> first | decide | norm_num

private theorem floor5 : Floor 5 4 (576 / 1001) (4608 / 5005) := by
  have h : Floor 7 3 (720 / 1001) (972 / 1001) := by
    apply floor_step floor11 <;> first | decide | norm_num
  apply floor_step h <;> first | decide | norm_num

theorem repetition_of_sparse {G : Type u} [Group G] [Finite G]
    (he : 2 ∣ Nat.card G)
    (h : (3 ∣ Nat.card G ∧ 4 / 15 ≤ rate (Nat.card G)) ∨ 2 / 7 ≤ rate (Nat.card G))
    (hs : 1 ≤ rate (Nat.card G) + sparseRate (Nat.card G).primeFactors)
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g) : Repeated H := by
  let n := Nat.card G ^ 3
  have hpos := Nat.card_pos (α := G)
  have hn : 0 < n := pow_pos hpos 3
  have h8 : 8 ∣ n := pow_dvd_pow_of_dvd he 3
  have hn' : 1 < n := by have := Nat.le_of_dvd hn h8; omega
  have heq : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hr : rate n = rate (Nat.card G) := by simp only [rate, heq]
  have h1 : 4 / 15 ≤ rate n := by rw [hr]; rcases h with h | h <;> linarith
  have hdn : Nat.card G ∣ n := dvd_pow_self _ (by decide : 3 ≠ 0)
  have h2 : 24 ∣ n ∨ (4 ∣ n ∧ 2 / 7 ≤ rate n) := by
    rcases h with ⟨h3, _⟩ | h
    · exact .inl ((show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd h8 (h3.trans hdn))
    · exact .inr ⟨dvd_trans (by decide) h8, hr.symm ▸ h⟩
  refine repetition_of_local hn' hdn (sufficient_mixed hn h2 h1 ?_) hc P
  intro D hd _ hm
  have hsp := sparse_exclusion hn hd hm
  rw [hr]
  rw [heq] at hsp
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (n : ℚ))]

theorem five_primes_without_three {G : Type u} [Group G] [Finite G]
    (ho : ¬3 ∣ Nat.card G) (hn : (Nat.card G).primeFactors.card ≤ 5)
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  by_cases h2 : 2 ∣ Nat.card G
  · let S := (Nat.card G).primeFactors
    have hm : 2 ∈ S := Nat.prime_two.mem_primeFactors h2 Nat.card_pos.ne'
    have hq (q : ℕ) (hq : q ∈ S.erase 2) : q.Prime ∧ 5 ≤ q := by
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have h3 : q ≠ 3 := fun e => ho (e ▸ Nat.dvd_of_mem_primeFactors hq)
      have h4 : q ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
      exact ⟨hp, by have := hp.two_le; omega⟩
    have hl := floor5 (S.erase 2) (by rw [card_erase_of_mem hm]; change S.card ≤ 5 at hn; omega) hq
    have hb := band_insert hl (notMem_erase 2 S) (by decide : 1 ≤ 2) le_rfl
      (by norm_num) (by norm_num)
    rw [insert_erase hm] at hb
    obtain ⟨h0, h1⟩ := hb
    push_cast at h0 h1
    apply repetition_of_sparse h2 _ _ hc P
    · right
      change 2 / 7 ≤ emptyRate S
      linarith
    · change 1 ≤ emptyRate S + sparseRate S
      linarith
  · exact odd_five_primes h2 hn hc H g P

end HerzogSchonheim
