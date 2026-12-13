module

public import HerzogSchonheim.FiberBound
import all HerzogSchonheim.LocalArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two projected cosets suffice whenever their indices divide all the others -/

public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {M : ℕ}

private theorem coset_count (hm : 0 < M) (hd : Nat.card G ∣ M)
    (A : Subgroup G) (a : G) :
    (Nat.card G : ℚ) * (multiples M A.index).card = (M : ℚ) * (a • (A : Set G)).ncard := by
  have he : (a • (A : Set G)).ncard = Nat.card A := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup a)
  rw [multiple_count hm (A.index_dvd_card.trans hd),he,div_eq_mul_inv,inv_index_eq,
    mul_left_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem two_heads (hm : 0 < M) (hd : Nat.card G ∣ M) (A B : Subgroup G) (a b : G) :
    (Nat.card G : ℚ) * (multiples M A.index ∪ multiples M B.index).card ≤
    (M : ℚ) * (a • (A : Set G) ∪ b • (B : Set G)).ncard := by
  have h : (M:ℚ) * (a • (A : Set G) ∩ b • (B : Set G)).ncard ≤
      (Nat.card G : ℚ) * (multiples M A.index ∩ multiples M B.index).card := by
    rcases (a • (A : Set G) ∩ b • (B : Set G)).eq_empty_or_nonempty with h0 | ⟨x,hx,hy⟩
    · rw [h0,Set.ncard_empty,Nat.cast_zero,mul_zero]
      positivity
    have hu : a • (A : Set G) ∩ b • (B : Set G) = x • ((A ⊓ B : Subgroup G) : Set G) := by
      rw [(leftCoset_eq_iff A).mpr ((mem_leftCoset_iff a).mp hx),
        (leftCoset_eq_iff B).mpr ((mem_leftCoset_iff b).mp hy)]
      ext y
      simp only [Set.mem_inter_iff,mem_leftCoset_iff,SetLike.mem_coe,Subgroup.mem_inf]
    rw [hu,← coset_count hm hd]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x h
    obtain ⟨hx,hx'⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hx,(Subgroup.index_dvd_of_le inf_le_left).trans hx'⟩,
      mem_filter.mpr ⟨hx,(Subgroup.index_dvd_of_le inf_le_right).trans hx'⟩⟩
  have ht := congrArg (Nat.cast : ℕ → ℚ) (card_union_add_card_inter
    (multiples M A.index) (multiples M B.index))
  have hs := congrArg (Nat.cast : ℕ → ℚ) (Set.ncard_union_add_ncard_inter
    (a • (A : Set G)) (b • (B : Set G)))
  simp only [Nat.cast_add] at ht hs
  linarith only [h,coset_count hm hd A a,coset_count hm hd B b,
    congrArg ((Nat.card G : ℚ) * ·) ht,congrArg ((M:ℚ) * ·) hs]

variable {ι : Type v} {S : Finset ι} {U : ι → Subgroup G} {a : ι → G}

theorem covered_by_two (hm : 0 < M) (hd : Nat.card G ∣ M)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (h : ∀ k ∈ S, (U i).index ∣ (U k).index ∨ (U j).index ∣ (U k).index) :
    (Nat.card G : ℚ) * (hits M (indices U S)).card ≤
      (M:ℚ) * Set.ncard {x : G | ∃ k ∈ S, x ∈ a k • (U k : Set G)} := by
  refine le_trans ?_ ((two_heads hm hd (U i) (U j) (a i) (a j)).trans ?_)
  · refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro x hx
    obtain ⟨hx,k,hk,hkx⟩ := mem_index_hits.mp hx
    apply mem_union.mpr
    exact (h k hk).imp (fun h => mem_filter.mpr ⟨mem_range.mpr hx,h.trans hkx⟩)
      (fun h => mem_filter.mpr ⟨mem_range.mpr hx,h.trans hkx⟩)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard fun x h =>
    h.elim (fun h => ⟨i,hi,h⟩) (fun h => ⟨j,hj,h⟩))

end HerzogSchonheim
