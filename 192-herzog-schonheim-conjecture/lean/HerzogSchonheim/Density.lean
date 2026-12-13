module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Exact arithmetic densities

For distinct divisors of n we count gcd classes modulo n². Every chosen
class then has exactly its Euler-product weight. Zero is an additional
point of the union, proving strictness without a limiting argument.
-/

@[expose] public section

namespace HerzogSchonheim

open Finset

/-- Reciprocal of the smooth-number mass for the primes dividing n. -/
def rate (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)

theorem totient_rate (n : ℕ) : (n.totient : ℚ) = n * rate n :=
  Nat.totient_eq_mul_prod_factors n

theorem rate_anti {m n : ℕ} (h : m ∣ n) (hn : 0 < n) : rate n ≤ rate m := by
  apply prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono h hn.ne')
  · intro p hp
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  · intro p _ _
    exact sub_le_self _ (by positivity)

/-- The union of the divisibility events inside one full period. -/
def hits (M : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (range M).filter fun x => ∃ d ∈ D, d ∣ x

theorem mem_hits {M x : ℕ} {D : Finset ℕ} :
    x ∈ hits M D ↔ x < M ∧ ∃ d ∈ D, d ∣ x := by simp [hits]

theorem atom_weight {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (#{x ∈ range (n ^ 2) | (n ^ 2).gcd x = d} : ℚ) =
      (n : ℚ) ^ 2 * rate n * (d : ℚ)⁻¹ := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have hN := pow_pos hn 2
  have h1 : d ∣ n ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hd _
  have h2 : n ∣ n ^ 2 / d := by
    rw [Nat.dvd_div_iff_mul_dvd h1, sq]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have h3 := Nat.div_dvd_of_dvd h1
  have he : rate (n ^ 2 / d) = rate n := by
    refine le_antisymm (rate_anti h2 (Nat.div_pos (Nat.le_of_dvd hN h1) hd0)) ?_
    have h4 := rate_anti h3 hN
    simpa only [rate, Nat.primeFactors_pow n (by decide : 2 ≠ 0)] using h4
  rw [← Nat.totient_div_of_dvd h1, totient_rate, he, Nat.cast_div h1
    (by exact_mod_cast hd0.ne' : (d : ℚ) ≠ 0), Nat.cast_pow]
  ring

theorem strict_atoms {n : ℕ} {D : Finset ℕ} (hn : 1 < n) (hD : D.Nonempty)
    (hd : ∀ d ∈ D, d ∣ n) :
    (n : ℚ) ^ 2 * rate n * (∑ d ∈ D, (d : ℚ)⁻¹) < (hits (n ^ 2) D).card := by
  let A (d : ℕ) := (range (n ^ 2)).filter fun x => (n ^ 2).gcd x = d
  have h0 := Nat.zero_lt_of_lt hn
  have hN := pow_pos h0 2
  have hdis : (D : Set ℕ).PairwiseDisjoint A := by
    intro d _ e _ hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have hs : D.biUnion A ⊂ hits (n ^ 2) D := by
    constructor
    · intro x hx
      obtain ⟨d, h, ha⟩ := mem_biUnion.mp hx
      obtain ⟨hr, he⟩ := mem_filter.mp ha
      exact mem_hits.mpr ⟨mem_range.mp hr, d, h, he ▸ Nat.gcd_dvd_right _ _⟩
    · intro h
      obtain ⟨d, hm⟩ := hD
      obtain ⟨e, he, ha⟩ := mem_biUnion.mp (h (mem_hits.mpr ⟨hN, d, hm, dvd_zero _⟩))
      have heq : n ^ 2 = e := by simpa using (mem_filter.mp ha).2
      have hlt : n < n ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right h0 hn
      exact hlt.not_ge (heq.symm ▸ Nat.le_of_dvd h0 (hd e he))
  have hc := card_lt_card hs
  rw [Finset.card_biUnion hdis] at hc
  rw [Finset.mul_sum]
  have hw (d : ℕ) (h : d ∈ D) :
      (n : ℚ) ^ 2 * rate n * (d : ℚ)⁻¹ = (A d).card := (atom_weight h0 (hd d h)).symm
  rw [sum_congr rfl hw, ← Nat.cast_sum]
  exact_mod_cast hc

/-- Spacing lemma. If every two generators (including a generator paired
with itself) share a prime at least k, k consecutive translates are disjoint. -/
theorem hits_spacing {M k : ℕ} {D : Finset ℕ} (hM : 0 < M) (hd : ∀ d ∈ D, d ∣ M)
    (hp : ∀ d ∈ D, ∀ e ∈ D, ∃ p, k ≤ p ∧ p ∣ d ∧ p ∣ e) :
    k * (hits M D).card ≤ M := by
  let f (z : ℕ × ℕ) := (z.1 + z.2) % M
  have h : ((range k) ×ˢ hits M D).card ≤ (range M).card := by
    refine card_le_card_of_injOn f (fun _ _ => mem_range.mpr (Nat.mod_lt _ hM)) ?_
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
    obtain ⟨hi, hx'⟩ := mem_product.mp hx
    obtain ⟨hj, hy'⟩ := mem_product.mp hy
    obtain ⟨hxm, d, hD, hdx⟩ := mem_hits.mp hx'
    obtain ⟨hym, e, hE, hey⟩ := mem_hits.mp hy'
    obtain ⟨p, hkp, hpd, hpe⟩ := hp d hD e hE
    have hm : i + x ≡ j + y [MOD M] := he
    have hc : x ≡ y [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (hpd.trans hdx)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hpe.trans hey)).symm
    have hij := hc.add_right_cancel (hm.of_dvd (hpd.trans (hd d hD)))
    have eq := hij.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hkp) ((mem_range.mp hj).trans_le hkp)
    subst j
    exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' i hm).eq_of_lt_of_lt hxm hym)
  simpa using h

end HerzogSchonheim

public section
namespace HerzogSchonheim
open Finset

theorem coprime_count (s k : ℕ) :
    #{x ∈ range (k * s) | s.Coprime x} = k * s.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have h : range (k * s + s) = range (k * s) ∪ Ico (k * s) (k * s + s) := by
      ext x
      simp only [mem_union, mem_range, mem_Ico]
      omega
    rw [h, filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient]
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      (mem_range.mp (mem_filter.mp hx).1).not_ge (mem_Ico.mp (mem_filter.mp hx').1).1

/-- All hits are outside the residues coprime to a fixed witness. -/
theorem hits_exclude {s M : ℕ} {D : Finset ℕ} (hs : s ∣ M)
    (h : ∀ d ∈ D, ¬s.Coprime d) :
    ((hits M D).card : ℚ) + M * rate s ≤ M := by
  have hc : (hits M D).card + #{x ∈ range M | s.Coprime x} ≤ M := by
    have hdis : Disjoint (hits M D) ((range M).filter (s.Coprime ·)) := by
      refine Finset.disjoint_left.mpr fun x hx hc => ?_
      obtain ⟨_, d, hd, hx'⟩ := mem_hits.mp hx
      exact h d hd ((mem_filter.mp hc).2.coprime_dvd_right hx')
    rw [← card_union_of_disjoint hdis]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_range M)
  have he : #{x ∈ range M | s.Coprime x} = (M / s) * s.totient := by
    simpa only [Nat.div_mul_cancel hs] using coprime_count s (M / s)
  rw [he] at hc
  have hc' : ((hits M D).card : ℚ) + (M / s : ℕ) * (s.totient : ℚ) ≤ M := by exact_mod_cast hc
  rw [totient_rate, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hs] at hc'
  exact hc'

theorem rate_twice {s : ℕ} (hs : ¬2 ∣ s) : rate s = 2 * rate (2 * s) := by
  have hz : s ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
  have h2 : 2 ∉ s.primeFactors := fun h => hs (Nat.dvd_of_mem_primeFactors h)
  simp only [rate, Nat.primeFactors_mul (by decide : 2 ≠ 0) hz, Nat.prime_two.primeFactors,
    singleton_union, prod_insert h2]
  push_cast
  ring

end HerzogSchonheim
