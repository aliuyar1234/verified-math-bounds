module

public import HerzogSchonheim.LargeOdd
public import HerzogSchonheim.FourLarge
import Mathlib.Tactic.NormNum

/-! # The four-prime theorem for arbitrary finite groups -/

public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem Exponents.SevenData.price {H : ι → Subgroup G} {g : ι → G} {n : ℕ}
    (W : SevenData n H g) : MarkPrice n H := by
  by_cases h : ∃ i, (H i).index = 7
  · obtain ⟨i,hi⟩ := h
    exact W.all_seven (W.pow_all (by decide : Nat.Prime 7) (k := 1) hi)
  push Not at h
  by_cases h8 : ∃ i, (H i).index = 8
  · obtain ⟨i,hi⟩ := h8
    by_cases ha : 7 ∣ (H i).normalCore.index
    · exact W.eight hi ha
    exact W.tiny_inactive (.inl hi) ha
  push Not at h8
  by_cases h9 : ∃ i, (H i).index = 9
  · obtain ⟨i,hi⟩ := h9
    by_cases ha : 7 ∣ (H i).normalCore.index
    · exact W.nine hi ha
    exact W.tiny_inactive (.inr hi) ha
  push Not at h9
  by_cases h10 : ∃ i, (H i).index = 10
  · obtain ⟨i,hi⟩ := h10
    by_cases ha : 7 ∣ (H i).normalCore.index
    · exact W.ten hi ha
    exact W.inactive_ten hi ha
  push Not at h10
  have hn (p : ℕ) (hp : p.Prime) (hl : 7 < p) (i : ι) : (H i).index ≠ p := by
    intro he
    have := W.primes _ hp (he ▸ (H i).index_dvd_card.trans W.div)
    omega
  have hm (i : ι) : 12 ≤ (H i).index := by
    have := W.min _ (W.proper i)
    have := h i
    have := h8 i
    have := h9 i
    have := h10 i
    have := hn 11 (by decide) (by decide) i
    omega
  by_cases h12 : ∃ i, (H i).index = 12
  · obtain ⟨i,hi⟩ := h12
    exact W.twelve hm hi
  push Not at h12
  have hm' (i : ι) : 14 ≤ (H i).index := by
    have := hm i
    have := h12 i
    have := hn 13 (by decide) (by decide) i
    omega
  by_cases h14 : ∃ i, (H i).index = 14
  · obtain ⟨i,hi⟩ := h14
    exact W.fourteen hi hm'
  push Not at h14
  exact W.large fun i => by have := hm' i;have := h14 i;omega

/-- Theorem 49. The residual is chosen by its small permutation images. -/
theorem four_primes : FiniteHS.{u,v} 4 := by
  intro G _ _ hn ι _ hc H g P
  by_cases h210 : 210 ∣ Nat.card G
  swap
  · exact four_without_210 hn h210 hc H g P
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  have heq : (Nat.card G).primeFactors = {2,3,5,7} := by
    have hu : ({2,3,5,7} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
      have hh : ∀ q ∈ ({2,3,5,7} : Finset ℕ), Nat.Prime q ∧ q ∣ 210 := by decide
      exact fun q h => (hh _ h).1.mem_primeFactors ((hh _ h).2.trans h210) Nat.card_pos.ne'
    exact (eq_of_subset_of_card_le hu (hn.trans (by decide))).symm
  let n := Nat.card G ^ 8
  have he : n.primeFactors = {2,3,5,7} := (Nat.primeFactors_pow _ (by decide : 8 ≠ 0)).trans heq
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hn' : 0 < n := pow_pos Nat.card_pos _
  have hpad : 210^8 ∣ n := pow_dvd_pow_of_dvd h210 8
  have h10 : 10 ∣ n := (by decide : 10 ∣ 210^8).trans hpad
  have hr : rate n = 8/35 := by rw [rate,he];norm_num
  have hq (q : ℕ) (hq : q.Prime) (hqd : q ∣ n) : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    have hh := hq.mem_primeFactors hqd hn'.ne'
    rwa [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hh
  obtain ⟨N,⟨hN,hpn,hB⟩,hmin⟩ := six_residual.{u,v} (by decide : Nat.Prime 7) le_rfl hn' hd
    ((by decide : 720 ∣ 210^8).trans hpad)
  let := Fintype.ofFinite (G ⧸ N)
  have hh : N ≤ core H := marked_inactive hn' h10 hd hB
    (fun U a h h' => SevenData.price (H := U) (g := a)
      ⟨hn',hpad,N.card_subgroup_dvd_card.trans hd,hr,hq,hmin,h,h'⟩) P hi
  obtain ⟨pq,hq'⟩ := P.descend N fun i => hh.trans (core_le H i)
  have hsub : (Nat.card (G ⧸ N)).primeFactors ⊆ (Nat.card G).primeFactors.erase 7 := by
    intro q hq
    have hq1 : q ∣ N.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => hpn (e ▸ hq1),Nat.primeFactors_mono N.index_dvd_card Nat.card_pos.ne' hq⟩
  have h3 := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase 7).card ≤ 3 by
    rw [heq];decide)
  exact repeated_iff.mp (three_primes h3 hc _ _ pq) (fun i j e => hi ((hq' i).symm.trans (e.trans (hq' j))))

end HerzogSchonheim
