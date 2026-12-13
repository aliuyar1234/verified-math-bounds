module

public import HerzogSchonheim.Density
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact mass of divisibility by at most one prime -/

@[expose] public section
namespace HerzogSchonheim

open Finset

def emptyRate (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - (p : ℚ)⁻¹)

def sparseRate (S : Finset ℕ) : ℚ :=
  emptyRate S + ∑ p ∈ S, (p : ℚ)⁻¹ * emptyRate (S.erase p)

theorem sparse_insert {S : Finset ℕ} {p : ℕ} (h : p ∉ S) :
    sparseRate (insert p S) =
      (1 - (p : ℚ)⁻¹) * sparseRate S + (p : ℚ)⁻¹ * emptyRate S := by
  have prod {T : Finset ℕ} (ht : p ∉ T) :
      emptyRate (insert p T) = (1 - (p : ℚ)⁻¹) * emptyRate T :=
    prod_insert ht
  have hs : ∑ q ∈ S, (q : ℚ)⁻¹ * emptyRate ((insert p S).erase q) =
      (1 - (p : ℚ)⁻¹) * ∑ q ∈ S, (q : ℚ)⁻¹ * emptyRate (S.erase q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    have hne : p ≠ q := by rintro rfl; contradiction
    rw [erase_insert_of_ne hne, prod (fun h' => h (mem_of_mem_erase h'))]
    ring
  unfold sparseRate
  rw [prod h, sum_insert h, erase_insert h, hs]
  ring

def avoid (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range M).filter fun x => (∏ p ∈ S, p).Coprime x

theorem avoid_iff {M x : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    x ∈ avoid M S ↔ x < M ∧ ∀ p ∈ S, ¬p ∣ x := by
  rw [avoid, mem_filter, mem_range, Nat.coprime_prod_left_iff]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h =>
    (hs p h).coprime_iff_not_dvd

theorem avoid_count {M : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hd : (∏ p ∈ S, p) ∣ M) : ((avoid M S).card : ℚ) = M * emptyRate S := by
  have he : (∏ p ∈ S, p).primeFactors = S := by
    clear hd
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S h ih =>
      have hp := hs p (mem_insert_self _ _)
      have hs' (q : ℕ) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
      have hz := prod_pos (fun q hq => (hs' q hq).pos)
      rw [prod_insert h, Nat.primeFactors_mul hp.ne_zero hz.ne', hp.primeFactors,
        ih hs', singleton_union]
  let a := ∏ p ∈ S, p
  have hcard : (avoid M S).card = M / a * a.totient := by
    simpa only [avoid, a, Nat.div_mul_cancel hd] using coprime_count a (M / a)
  have heq : rate a = emptyRate S := by unfold rate a; rw [he]; rfl
  rw [hcard, Nat.cast_mul, totient_rate, heq, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]

/-- Every mixed-support hit avoids the empty class and every singleton
prime class. The counts hold for unbounded exponents. -/
theorem sparse_exclusion {n : ℕ} (hn : 0 < n) {D : Finset ℕ} (hd : ∀ d ∈ D, d ∣ n)
    (hm : ∀ d ∈ D, ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ d ∧ s ∣ d) :
    ((hits (n ^ 2) D).card : ℚ) + (n : ℚ) ^ 2 * sparseRate n.primeFactors ≤ (n : ℚ) ^ 2 := by
  let S := n.primeFactors
  let M := n ^ 2
  let E := avoid M S
  let A (p : ℕ) := avoid M (S.erase p) \ E
  have hp (p : ℕ) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hp' (p q : ℕ) (h : q ∈ S.erase p) := hp q (mem_of_mem_erase h)
  have hdiv : (∏ p ∈ S, p) ∣ M := by
    unfold M
    rw [sq]
    exact dvd_mul_of_dvd_left (Nat.prod_primeFactors_dvd n) _
  have sub (p : ℕ) : E ⊆ avoid M (S.erase p) := by
    intro x h
    obtain ⟨hl, ha⟩ := (avoid_iff hp).mp h
    exact (avoid_iff (hp' p)).mpr ⟨hl, fun q hq => ha q (mem_of_mem_erase hq)⟩
  have count (p : ℕ) (h : p ∈ S) : ((A p).card : ℚ) =
      M * ((p : ℚ)⁻¹ * emptyRate (S.erase p)) := by
    have hdiv' := (Finset.prod_dvd_prod_of_subset (S.erase p) S (fun x => x) (erase_subset p S)).trans hdiv
    have hs : ((A p).card : ℚ) + (E.card : ℚ) = (avoid M (S.erase p)).card :=
      by exact_mod_cast card_sdiff_add_card_eq_card (sub p)
    have hz : (E.card : ℚ) = M * emptyRate S := avoid_count hp hdiv
    have he : emptyRate S = (1 - (p : ℚ)⁻¹) * emptyRate (S.erase p) := by
      unfold emptyRate
      rw [← mul_prod_erase _ _ h]
    rw [hz, he, avoid_count (hp' p) hdiv'] at hs
    linarith
  have hdvd {p x : ℕ} (h : x ∈ A p) : p ∣ x := by
    obtain ⟨h, he⟩ := mem_sdiff.mp h
    obtain ⟨hl, ha⟩ := (avoid_iff (hp' p)).mp h
    by_contra ht
    apply he
    refine (avoid_iff hp).mpr ⟨hl, fun q hq => ?_⟩
    by_cases hqp : q = p
    · exact hqp ▸ ht
    exact ha q (mem_erase.mpr ⟨hqp, hq⟩)
  have hdis : (S : Set ℕ).PairwiseDisjoint A := by
    intro p hp₁ q _ hne
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact ((avoid_iff (hp' q)).mp (mem_sdiff.mp hx').1).2 p (mem_erase.mpr ⟨hne, hp₁⟩) (hdvd hx)
  have hedis : Disjoint E (S.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x h hx => ?_
    obtain ⟨p, _, ha⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp ha).2 h
  have heq : ((E ∪ S.biUnion A).card : ℚ) = M * sparseRate S := by
    rw [card_union_of_disjoint hedis, card_biUnion hdis, Nat.cast_add, Nat.cast_sum,
      show (E.card : ℚ) = M * emptyRate S from avoid_count hp hdiv, sum_congr rfl count,
      sparseRate, mul_add, mul_sum]
  have hsub : E ∪ S.biUnion A ⊆ range M := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    obtain ⟨p, _, ha⟩ := mem_biUnion.mp h
    exact (mem_filter.mp (mem_sdiff.mp ha).1).1
  have hno : Disjoint (hits M D) (E ∪ S.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x h hx => ?_
    obtain ⟨_, d, hD, hdx⟩ := mem_hits.mp h
    obtain ⟨r, s, hr, hs, hrs, hrd, hsd⟩ := hm d hD
    have hr' := hr.mem_primeFactors (hrd.trans (hd d hD)) hn.ne'
    have hs' := hs.mem_primeFactors (hsd.trans (hd d hD)) hn.ne'
    rcases mem_union.mp hx with he | ha
    · exact ((avoid_iff hp).mp he).2 r hr' (hrd.trans hdx)
    obtain ⟨p, _, ha⟩ := mem_biUnion.mp ha
    have hu := ((avoid_iff (hp' p)).mp (mem_sdiff.mp ha).1).2
    by_cases h : r = p
    · subst p
      exact hu s (mem_erase.mpr ⟨hrs.symm, hs'⟩) (hsd.trans hdx)
    exact hu r (mem_erase.mpr ⟨h, hr'⟩) (hrd.trans hdx)
  have h := card_le_card (union_subset (show hits M D ⊆ range M from filter_subset _ _) hsub)
  rw [card_union_of_disjoint hno, card_range] at h
  rw [← Nat.cast_pow, ← heq]
  exact_mod_cast h

end HerzogSchonheim
