module

public import HerzogSchonheim.Criterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Prime ranges certified by the Euler-product criterion -/

public section
namespace HerzogSchonheim

open Finset

private def Lower (p k : ℕ) (b : ℚ) : Prop :=
  ∀ s : Finset ℕ, s.card ≤ k → (∀ q ∈ s, q.Prime ∧ p ≤ q) →
    b ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹)

private theorem lower_zero (p : ℕ) : Lower p 0 1 := by
  intro s h _
  simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]

private theorem lower_step {p q k : ℕ} {a b : ℚ} (h : Lower q k b)
    (hp : 1 ≤ p) (hgap : ∀ t ∈ Ioo p q, ¬Nat.Prime t)
    (hb : 0 ≤ b) (ha : a ≤ 1) (hab : a ≤ (1 - (p : ℚ)⁻¹) * b) :
    Lower p (k + 1) a := by
  intro s hc hs
  rcases s.eq_empty_or_nonempty with h0 | h0
  · simpa [h0] using ha
  let m := s.min' h0
  have hm : m ∈ s := min'_mem s h0
  have hpm := (hs m hm).2
  have hnext (x : ℕ) (hx : x ∈ s.erase m) : x.Prime ∧ q ≤ x := by
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    refine ⟨(hs x hx').1, le_of_not_gt fun hlt => ?_⟩
    exact hgap x (mem_Ioo.mpr ⟨hpm.trans_lt (lt_of_le_of_ne (min'_le _ _ hx') hne.symm), hlt⟩)
      (hs x hx').1
  have hlow := h (s.erase m) (by rw [card_erase_of_mem hm]; omega) hnext
  rw [← prod_erase_mul _ _ hm, mul_comm]
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hpm' : (p : ℚ) ≤ m := by exact_mod_cast hpm
  have hinv := inv_anti₀ (lt_of_lt_of_le zero_lt_one hp') hpm'
  exact hab.trans (mul_le_mul (sub_le_sub_left hinv _) hlow hb
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp'.trans hpm'))))

private theorem lower_odd_tail : Lower 5 4 (384 / 715) := by
  have h₁ : Lower 13 1 (12 / 13) := lower_step (lower_zero 14)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Lower 11 2 (120 / 143) := lower_step h₁
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have h₃ : Lower 7 3 (720 / 1001) := lower_step h₂
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact lower_step h₃ (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem rate_odd_five {n : ℕ} (h : ¬2 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    1 / 3 ≤ rate n := by
  have l : Lower 3 5 (1 / 3) := lower_step lower_odd_tail
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  apply l _ hc
  intro p hp
  have h2 : p ≠ 2 := fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hp)
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact ⟨hpr, by have := hpr.two_le; omega⟩

theorem rate_two {n : ℕ} (hc : n.primeFactors.card ≤ 2) : 1 / 3 ≤ rate n := by
  have h : Lower 3 1 (2 / 3) := lower_step (lower_zero 4)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have l : Lower 2 2 (1 / 3) := lower_step h
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact l _ hc fun _ hp => ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.prime_of_mem_primeFactors hp).two_le⟩

theorem rate_three_without_three {n : ℕ} (h : ¬3 ∣ n) (hc : n.primeFactors.card ≤ 3) :
    1 / 3 ≤ rate n := by
  have h₁ : Lower 7 1 (6 / 7) := lower_step (lower_zero 8)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Lower 5 2 (24 / 35) := lower_step h₁
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : 2 ∣ n
  · by_cases hn : n = 0
    · simp [hn] at h
    have hm := Nat.prime_two.mem_primeFactors h2 hn
    have htail := h₂ (n.primeFactors.erase 2) (by rw [card_erase_of_mem hm]; omega)
    have hq (q : ℕ) (hq : q ∈ n.primeFactors.erase 2) : q.Prime ∧ 5 ≤ q := by
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have h3 : q ≠ 3 := fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hq)
      have h4 : q ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
      exact ⟨hp, by have := hp.two_le; omega⟩
    unfold rate
    rw [← prod_erase_mul _ _ hm]
    push_cast
    linarith [htail hq]
  · exact rate_odd_five h2 (by omega)

universe u v

/-- Two-prime base case, without a solvability assumption. -/
theorem two_primes : FiniteHS.{u,v} 2 := by
  intro G _ _ hn ι _ hc H g P
  exact repetition_of_rate (rate_two hn) hc P

theorem odd_five_primes {G : Type u} [Group G] [Finite G]
    (ho : ¬2 ∣ Nat.card G) (hn : (Nat.card G).primeFactors.card ≤ 5)
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι) (H : ι → Subgroup G)
    (g : ι → G) (P : IsPartition H g) : Repeated H :=
  repetition_of_rate (rate_odd_five ho hn) hc P

theorem three_primes_without_three {G : Type u} [Group G] [Finite G]
    (ho : ¬3 ∣ Nat.card G) (hn : (Nat.card G).primeFactors.card ≤ 3)
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι) (H : ι → Subgroup G)
    (g : ι → G) (P : IsPartition H g) : Repeated H :=
  repetition_of_rate (rate_three_without_three ho hn) hc P


/-- The only two exceptional supports of size at most five after excluding
5 and 7 consist of 2, 3, 11, 13 and one of 17 and 19. -/
theorem rare_tail {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hc : n.primeFactors.card ≤ 5) (hr : rate n < 4 / 15)
    (h5 : ¬5 ∣ n) (h7 : ¬7 ∣ n) :
    n.primeFactors = {2,3,11,13,17} ∨ n.primeFactors = {2,3,11,13,19} := by
  let S := (n.primeFactors.erase 2).erase 3
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 6) h6) hn.ne'
  have h3 := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 6) h6) hn.ne'
  have h3' : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide, h3⟩
  have hs : S.card ≤ 3 := by
    unfold S
    rw [card_erase_of_mem h3', card_erase_of_mem h2]
    omega
  have he : n.primeFactors = insert 2 (insert 3 S) := by
    unfold S
    rw [insert_erase h3', insert_erase h2]
  let f (p : ℕ) := 1 - (p : ℚ)⁻¹
  have hlt : ∏ p ∈ S, f p < 4 / 5 := by
    unfold rate at hr
    rw [he, prod_insert (by simp [S] : 2 ∉ insert 3 S),
      prod_insert (notMem_erase 3 _)] at hr
    push_cast at hr
    unfold f
    linarith
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hne3, h⟩ := mem_erase.mp h
    obtain ⟨hne2, h⟩ := mem_erase.mp h
    have hpr := Nat.prime_of_mem_primeFactors h
    have hne5 : p ≠ 5 := fun e => h5 (e ▸ Nat.dvd_of_mem_primeFactors h)
    have hne7 : p ≠ 7 := fun e => h7 (e ▸ Nat.dvd_of_mem_primeFactors h)
    have hsmall : ∀ t ∈ range 11, Nat.Prime t → t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
    refine ⟨hpr, le_of_not_gt fun hlt => ?_⟩
    have := hsmall p (mem_range.mpr hlt) hpr
    omega
  have h19 : Lower 19 1 (18 / 19) := by
    apply lower_step (lower_zero 20) <;> first | decide | norm_num
  have h17 : Lower 17 2 (288 / 323) := by
    apply lower_step h19 <;> first | decide | norm_num
  have h13 : Lower 13 3 (4 / 5) := by
    apply lower_step h17 <;> first | decide | norm_num
  have hm11 : 11 ∈ S := by
    by_contra ht
    apply hlt.not_ge
    refine h13 _ hs fun p h => ⟨(hp p h).1, ?_⟩
    have h11 : p ≠ 11 := fun e => ht (e ▸ h)
    have h12 : p ≠ 12 := fun e => absurd (e ▸ (hp p h).1 : Nat.Prime 12) (by decide)
    have := (hp p h).2
    omega
  have hs' : (S.erase 11).card ≤ 2 := by rw [card_erase_of_mem hm11]; omega
  have hm13 : 13 ∈ S.erase 11 := by
    by_contra ht
    have hu := h17 (S.erase 11) hs' (fun p h => by
      obtain ⟨hne, hs⟩ := mem_erase.mp h
      obtain ⟨hpr, hl⟩ := hp p hs
      have h13 : p ≠ 13 := fun e => ht (by rw [← e]; exact mem_erase.mpr ⟨hne, hs⟩)
      have small : ∀ t ∈ Ico 11 17, Nat.Prime t → t = 11 ∨ t = 13 := by decide
      exact ⟨hpr, le_of_not_gt fun hlt => (small p (mem_Ico.mpr ⟨hl, hlt⟩) hpr).elim hne h13⟩)
    rw [← mul_prod_erase _ _ hm11] at hlt
    unfold f at hlt
    push_cast at hlt
    linarith
  let T := (S.erase 11).erase 13
  have hs'' : T.card ≤ 1 := by unfold T; rw [card_erase_of_mem hm13]; omega
  have hx : ∃ p ∈ T, p < 23 := by
    by_contra! h
    have h23 : Lower 23 1 (22 / 23) := by
      apply lower_step (lower_zero 24) <;> first | decide | norm_num
    have hu := h23 T hs'' (fun p h' =>
      ⟨(hp p (mem_of_mem_erase (mem_of_mem_erase h'))).1, h p h'⟩)
    rw [← mul_prod_erase _ _ hm11, ← mul_prod_erase _ _ hm13] at hlt
    unfold f at hlt
    unfold T at hu
    push_cast at hlt
    linarith
  obtain ⟨p, hmem, h23⟩ := hx
  have ht : T = {p} := by
    ext x
    exact ⟨fun h => mem_singleton.mpr (card_le_one.mp hs'' x h p hmem),
      fun h => (mem_singleton.mp h).symm ▸ hmem⟩
  have hn' : n.primeFactors = {2,3,11,13,p} := by
    unfold T at ht
    rw [he, ← insert_erase hm11, ← insert_erase hm13, ht]
  obtain ⟨hne13, hmem⟩ := mem_erase.mp hmem
  obtain ⟨hne11, hmem⟩ := mem_erase.mp hmem
  obtain ⟨hpr, h11⟩ := hp p hmem
  have small : ∀ t ∈ Ico 11 23, Nat.Prime t → t ≠ 11 → t ≠ 13 → t = 17 ∨ t = 19 := by decide
  rcases small p (mem_Ico.mpr ⟨h11, h23⟩) hpr hne11 hne13 with rfl | rfl
  · exact .inl hn'
  · exact .inr hn'

end HerzogSchonheim
