module

public import HerzogSchonheim.LocalBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Theorem I, for arbitrary prime powers and arbitrary finite groups -/

public section
namespace HerzogSchonheim
open Finset
universe u v

private theorem rate_23p {p n : ℕ} (hp : 5 ≤ p) (h : n.primeFactors ⊆ {2,3,p}) :
    4 / 15 ≤ rate n := by
  let f : ℕ → ℚ := fun q => 1 - (q : ℚ)⁻¹
  have hp' : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hn (q : ℕ) (hq : q ∈ ({2,3,p} : Finset ℕ)) : 0 ≤ f q := by
    have hu : 1 ≤ q := by simp at hq; omega
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hu : (1 : ℚ) ≤ q))
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ h hn
    (fun q _ _ => sub_le_self _ (by positivity)))
  have h2 : 2 ∉ ({3,p} : Finset ℕ) := by simp; omega
  have h3 : 3 ∉ ({p} : Finset ℕ) := by simp; omega
  rw [prod_insert h2, prod_insert h3, prod_singleton]
  push_cast
  linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 5) hp']

private theorem local_23p {p n : ℕ} (hn : 0 < n) (hp : 5 ≤ p) (h24 : 24 ∣ n)
    (h6p : 6 * p ∣ n) (h : n.primeFactors ⊆ {2,3,p}) : LocalBound.{u,v} n := by
  have hr := rate_23p hp h
  apply sufficient_mixed hn (.inl h24) hr
  intro D hd _ hD
  have hm (d : ℕ) (hmem : d ∈ D) : 6 ∣ d ∨ 2 * p ∣ d ∨ 3 * p ∣ d := by
    obtain ⟨r, s, hpr, hps, hrs, hrd, hsd⟩ := hD d hmem
    have hmul := ((Nat.coprime_primes hpr hps).mpr hrs).mul_dvd_of_dvd_of_dvd hrd hsd
    have hr' := h (hpr.mem_primeFactors (hrd.trans (hd d hmem)) hn.ne')
    have hs' := h (hps.mem_primeFactors (hsd.trans (hd d hmem)) hn.ne')
    simp only [mem_insert, mem_singleton] at hr' hs'
    rcases hr' with rfl | rfl | rfl <;> rcases hs' with hs | hs | hs <;> rw [hs] at hmul hrs <;>
      first | exact (hrs rfl).elim | exact Or.inl hmul | exact Or.inr (Or.inl hmul)
            | exact Or.inr (Or.inr hmul)
            | rw [mul_comm] at hmul; first | exact Or.inr (Or.inl hmul)
                                           | exact Or.inr (Or.inr hmul)
  have hc := mixed_count (pow_pos hn 2) hp
    (by rw [sq]; exact dvd_mul_of_dvd_left h6p _) hm
  rw [Nat.cast_pow] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

private theorem support_24 : Nat.primeFactors 24 = {2,3} := by
  rw [show 24 = 2 ^ 3 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  simp

/-- All orders supported on two, three and one further prime. -/
theorem repetition_23p {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : 5 ≤ p) (hpr : p.Prime) (hs : (Nat.card G).primeFactors ⊆ {2,3,p})
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g) : Repeated H := by
  let n := 24 * p * Nat.card G
  have hG := Nat.card_pos (α := G)
  have hn : 0 < n := by unfold n; positivity
  have h24 : 24 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h6p : 6 * p ∣ n := dvd_mul_of_dvd_left (Nat.mul_dvd_mul (by decide : 6 ∣ 24) dvd_rfl) _
  have hs' : n.primeFactors ⊆ {2,3,p} := by
    unfold n
    rw [Nat.primeFactors_mul (by positivity) hG.ne',
      Nat.primeFactors_mul (by decide) hpr.ne_zero, support_24, hpr.primeFactors]
    exact union_subset (by simp) hs
  have hn' := Nat.le_of_dvd hn h24
  exact repetition_of_local (by omega : 1 < n) (dvd_mul_left _ _)
    (local_23p hn hp h24 h6p hs') hc P

/-- Theorem I. -/
theorem three_primes : FiniteHS.{u,v} 3 := by
  intro G _ _ hn ι _ hc H g P
  by_cases h2 : 2 ∣ Nat.card G
  · by_cases h3 : 3 ∣ Nat.card G
    · let S := (Nat.card G).primeFactors
      have hG := Nat.card_pos (α := G)
      have hs : ({2,3} : Finset ℕ) ⊆ S := by
        exact insert_subset (Nat.prime_two.mem_primeFactors h2 hG.ne')
          (singleton_subset_iff.mpr (Nat.prime_three.mem_primeFactors h3 hG.ne'))
      by_cases hl : S.card ≤ 2
      · exact two_primes hl hc H g P
      have ht : (S \ {2,3}).card = 1 := by
        rw [card_sdiff_of_subset hs, show ({2,3} : Finset ℕ).card = 2 by decide]
        change S.card ≤ 3 at hn
        omega
      obtain ⟨p, hp⟩ := card_eq_one.mp ht
      obtain ⟨hm, he⟩ := mem_sdiff.mp (show p ∈ S \ {2,3} by rw [hp]; simp)
      have hpr := Nat.prime_of_mem_primeFactors hm
      have h4 : p ≠ 4 := fun e => absurd (e ▸ hpr : Nat.Prime 4) (by decide)
      have h5 : 5 ≤ p := by have := hpr.two_le; simp at he; omega
      refine repetition_23p h5 hpr ?_ hc P
      intro q hq
      by_cases hq' : q ∈ ({2,3} : Finset ℕ)
      · simp at hq' ⊢
        tauto
      have heq : q ∈ S \ {2,3} := mem_sdiff.mpr ⟨hq, hq'⟩
      rw [hp, mem_singleton] at heq
      simp [heq]
    · exact three_primes_without_three h3 hn hc H g P
  · exact odd_five_primes h2 (by omega) hc H g P

end HerzogSchonheim
