module

public import HerzogSchonheim.Boundary
import all HerzogSchonheim.LocalArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Arithmetic cost of the union, with exact discounts for omitted classes -/

@[expose] public section
namespace HerzogSchonheim
open Finset

noncomputable def cost (n : ℕ) (D : Finset ℕ) : ℚ :=
  ((hits (n ^ 2) D).card : ℚ) / (n : ℚ) ^ 2

variable {n : ℕ} {D E : Finset ℕ}

theorem cost_le (hn : 0 < n) {b : ℚ} : cost n D ≤ b ↔
    ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * b := by
  rw [cost, div_le_iff₀ (by positivity), mul_comm b]

theorem cost_cover (n : ℕ) (h : ∀ d ∈ D, ∃ e ∈ E, e ∣ d) : cost n D ≤ cost n E := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _)
  intro x hx
  obtain ⟨hl,d,hd,hdx⟩ := mem_hits.mp hx
  obtain ⟨e,he,hed⟩ := h d hd
  exact mem_hits.mpr ⟨hl,e,he,hed.trans hdx⟩

theorem cost_mono (n : ℕ) (h : D ⊆ E) : cost n D ≤ cost n E :=
  cost_cover n fun d hd => ⟨d,h hd,dvd_rfl⟩

theorem cost_pair (n : ℕ) (D E : Finset ℕ) :
    cost n (D ∪ E) + cost n (D ∩ E) ≤ cost n D + cost n E := by
  have he : hits (n^2) (D ∪ E) = hits (n^2) D ∪ hits (n^2) E := by
    ext x
    simp only [mem_hits, mem_union]
    grind
  have hi : hits (n^2) (D ∩ E) ⊆ hits (n^2) D ∩ hits (n^2) E := by
    intro x h
    obtain ⟨a,d,b,c⟩ := mem_hits.mp h
    exact mem_inter.mpr ⟨mem_hits.mpr ⟨a,d,(mem_inter.mp b).1,c⟩,
      mem_hits.mpr ⟨a,d,(mem_inter.mp b).2,c⟩⟩
  unfold cost
  rw [he, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.add_le_add_left (card_le_card hi) _).trans_eq (card_union_add_card_inter _ _))) (sq_nonneg _)

theorem cost_union (n : ℕ) (D E : Finset ℕ) :
    cost n (D ∪ E) ≤ cost n D + cost n E :=
  (le_add_of_nonneg_right (show 0 ≤ cost n (D ∩ E) by unfold cost; positivity)).trans
    (cost_pair n D E)

theorem cost_one (hn : 0 < n) {d : ℕ} (hd : d ∣ n) : cost n {d} = (d : ℚ)⁻¹ := by
  have he : hits (n^2) {d} = multiples (n^2) d := by ext; simp [mem_hits,multiples]
  have hp := Nat.pos_of_dvd_of_pos hd hn
  rw [cost, he, multiple_count (pow_pos hn _) (by rw [sq]; exact dvd_mul_of_dvd_left hd _),
    Nat.cast_pow]
  field_simp

theorem cost_add (hn : 0 < n) (hd : ∀ d ∈ D, d ∣ n)
    (he : ∀ e ∈ E, e ∣ n)
    (hmiss : ∀ e ∈ E, ∀ d ∈ D, ¬d ∣ e) :
    cost n D + rate n * ∑ e ∈ E, (e : ℚ)⁻¹ ≤ cost n (D ∪ E) := by
  let A (e : ℕ) := (range (n ^ 2)).filter fun x => (n ^ 2).gcd x = e
  have ha : (E : Set ℕ).PairwiseDisjoint A := by
    intro d _ e _ hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have heq : ((E.biUnion A).card : ℚ) = (n : ℚ) ^ 2 * rate n * ∑ e ∈ E, (e : ℚ)⁻¹ := by
    rw [card_biUnion ha, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun e h => atom_weight hn (he e h)
  have hdis : Disjoint (hits (n ^ 2) D) (E.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_, d, h, hdx⟩ := mem_hits.mp hx
    obtain ⟨e, h', hx''⟩ := mem_biUnion.mp hx'
    apply hmiss e h' d h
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
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hh
  unfold cost
  rw [le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
    mul_comm (rate n * _), ← mul_assoc, ← heq, ← Nat.cast_add]
  exact Nat.cast_le.mpr hh

theorem cost_two (hn : 0 < n) {a b : ℕ} (hab : a*b ∣ n) :
    cost n {a,b} ≤ (a:ℚ)⁻¹ + (b:ℚ)⁻¹ - ((a:ℚ)*b)⁻¹ := by
  have ha := (dvd_mul_right a b).trans hab
  have hb := (dvd_mul_left b a).trans hab
  have hc : cost n ({a,b} : Finset ℕ) + cost n {a*b} ≤ cost n {a} + cost n {b} := by
    let A : Finset ℕ := {a, a*b}
    let B : Finset ℕ := {b, a*b}
    have h₁ : cost n A ≤ cost n {a} := by
      apply cost_cover
      simp [A]
    have h₂ : cost n B ≤ cost n {b} := by
      apply cost_cover
      simp [B]
    exact (add_le_add (cost_mono n (show ({a,b} : Finset ℕ) ⊆ A ∪ B by intro x hx; simp [A,B] at *; tauto))
      (cost_mono n (show ({a*b} : Finset ℕ) ⊆ A ∩ B by intro x hx; simp [A,B] at *; tauto))).trans
      ((cost_pair n A B).trans (add_le_add h₁ h₂))
  rw [cost_one hn ha, cost_one hn hb, cost_one hn hab, Nat.cast_mul] at hc
  exact le_sub_iff_add_le.mpr hc

end HerzogSchonheim
