module

public import HerzogSchonheim.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Discounting missing gcd classes and counting mixed supports -/

public section
namespace HerzogSchonheim
open Finset

/-- Subtract the gcd classes of forbidden divisors from a common-divisor bound. -/
theorem omit_classes {n : ℕ} (hn : 0 < n) {k : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, d ∣ n) (hk : ∀ d ∈ D, k ∣ d)
    (E : Finset ℕ) (he : ∀ e ∈ E, e ∣ n ∧ k ∣ e)
    (hab : ∀ e ∈ E, ∀ d ∈ D, ¬d ∣ e) :
    (k : ℚ) * (((hits (n ^ 2) D).card : ℚ) +
      (n : ℚ) ^ 2 * rate n * ∑ e ∈ E, (e : ℚ)⁻¹) ≤ (n : ℚ) ^ 2 := by
  let A (e : ℕ) := (range (n ^ 2)).filter fun x => (n ^ 2).gcd x = e
  have ha : (E : Set ℕ).PairwiseDisjoint A := by
    intro d _ e _ hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have heq : ((E.biUnion A).card : ℚ) = (n : ℚ) ^ 2 * rate n * ∑ e ∈ E, (e : ℚ)⁻¹ := by
    rw [card_biUnion ha, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun e h => atom_weight hn (he e h).1
  have hdis : Disjoint (hits (n ^ 2) D) (E.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_, d, h, hdx⟩ := mem_hits.mp hx
    obtain ⟨e, h', hx''⟩ := mem_biUnion.mp hx'
    apply hab e h' d h
    rw [← (mem_filter.mp hx'').2]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_of_dvd_left (hd d h) _) hdx
  have hsub : hits (n ^ 2) D ∪ E.biUnion A ⊆ hits (n ^ 2) (D ∪ E) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h0, d, hm, hv⟩ := mem_hits.mp hx
      exact mem_hits.mpr ⟨h0, d, mem_union_left _ hm, hv⟩
    · obtain ⟨e, h, ha'⟩ := mem_biUnion.mp hx
      obtain ⟨hr, hg⟩ := mem_filter.mp ha'
      exact mem_hits.mpr ⟨mem_range.mp hr, e, mem_union_right _ h, hg ▸ Nat.gcd_dvd_right _ _⟩
  have div (d : ℕ) (h : d ∈ D ∪ E) : d ∣ n ∧ k ∣ d :=
    (mem_union.mp h).elim (fun h => ⟨hd d h, hk d h⟩) (he d)
  have hu := hits_spacing (D := D ∪ E) (k := k) (pow_pos hn 2)
    (fun d h => by rw [sq]; exact dvd_mul_of_dvd_left (div d h).1 _)
    (fun d h e h' => ⟨k, le_rfl, (div d h).2, (div e h').2⟩)
  have hh := (Nat.mul_le_mul_left k (card_le_card hsub)).trans hu
  rw [card_union_of_disjoint hdis] at hh
  rw [← heq]
  exact_mod_cast hh

/-- The multiples of d in a full period, including residue zero. -/
def multiples (M d : ℕ) : Finset ℕ := (range M).filter (d ∣ ·)

theorem multiple_count {M d : ℕ} (hm : 0 < M) (hd : d ∣ M) :
    ((multiples M d).card : ℚ) = (M : ℚ) / d := by
  have h := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨a, ha⟩ := hd
  have he : (multiples M d).card = a := by
    rw [← card_range a]
    symm
    apply card_bij (fun i _ => d * i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (ha ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) h),
        dvd_mul_right _ _⟩
    · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left h eq
    · intro x hx
      obtain ⟨hx', i, rfl⟩ := mem_filter.mp hx
      rw [mem_range, ha] at hx'
      exact ⟨i, mem_range.mpr ((Nat.mul_lt_mul_left h).mp hx'), rfl⟩
  rw [he, ha, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]

/-- Bound the union of multiples of 6, 2p and 3p. Their pairwise overlaps
all contain the multiples of 6p. -/
theorem mixed_count {M p : ℕ} {D : Finset ℕ} (hm : 0 < M) (hp : 5 ≤ p) (h : 6 * p ∣ M)
    (hd : ∀ d ∈ D, 6 ∣ d ∨ 2 * p ∣ d ∨ 3 * p ∣ d) :
    ((hits M D).card : ℚ) ≤ (M : ℚ) * (4 / 15) := by
  let A := multiples M 6
  let B := multiples M (2 * p)
  let C := multiples M (3 * p)
  let E := multiples M (6 * p)
  have he2 : 2 * p ∣ 6 * p := Nat.mul_dvd_mul (by decide) dvd_rfl
  have he3 : 3 * p ∣ 6 * p := Nat.mul_dvd_mul (by decide) dvd_rfl
  have he6 : 6 ∣ 6 * p := dvd_mul_right _ _
  have sub : hits M D ⊆ A ∪ B ∪ C := by
    intro x hx
    obtain ⟨hx, d, hd', hv⟩ := mem_hits.mp hx
    rcases hd d hd' with h6 | h2 | h3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hx, h6.trans hv⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hx, h2.trans hv⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hx, h3.trans hv⟩)
  have mono {k : ℕ} (hv : k ∣ 6 * p) : E ⊆ multiples M k := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hv.trans (mem_filter.mp hx).2⟩
  have h1 := card_le_card (show E ⊆ A ∩ B from subset_inter (mono he6) (mono he2))
  have h2 := card_le_card (show E ⊆ (A ∪ B) ∩ C from
    subset_inter ((mono he6).trans subset_union_left) (mono he3))
  have hn : (hits M D).card + 2 * E.card ≤ A.card + B.card + C.card := by
    have := card_le_card sub
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter (A ∪ B) C
    omega
  have hq : ((hits M D).card : ℚ) + 2 * E.card ≤ (A.card : ℚ) + B.card + C.card :=
    by exact_mod_cast hn
  unfold A B C E at hq
  rw [multiple_count hm h, multiple_count hm (he6.trans h), multiple_count hm (he2.trans h),
    multiple_count hm (he3.trans h)] at hq
  push_cast at hq
  have hp' : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp at hq
  apply le_of_mul_le_mul_left _ hp0
  linarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℚ) M)]

end HerzogSchonheim
