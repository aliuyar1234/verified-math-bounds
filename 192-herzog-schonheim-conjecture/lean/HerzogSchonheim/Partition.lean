module

public import HerzogSchonheim.Quotient
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-! # Index restrictions and the mass identity -/

public section

namespace HerzogSchonheim

open scoped Pointwise

variable {G : Type*} [Group G] {ι : Type*} {H : ι → Subgroup G} {g : ι → G}

/-- A coset is never empty. A proper partition cannot have an index one part. -/
theorem IsPartition.one_lt_index [Fintype ι] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (i : ι) : 1 < (H i).index := by
  have := P.part_finiteIndex i
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨j, hji⟩ := exists_ne i
  apply Subgroup.one_lt_index_of_ne_top
  intro hi
  apply hji
  apply (P (g j)).unique (mem_own H g j)
  rw [mem_leftCoset_iff, hi]
  trivial

/-- Two cosets of coprime indices necessarily meet. No normality is required. -/
theorem not_coprime_of_disjoint [Finite G] {A B : Subgroup G} {x y : G}
    (hd : Disjoint (x • (A : Set G)) (y • (B : Set G))) :
    ¬A.index.Coprime B.index := by
  intro h
  let f : (G ⧸ (A ⊓ B : Subgroup G)) → (G ⧸ A) × (G ⧸ B) :=
    fun z => (Subgroup.quotientMapOfLE inf_le_left z, Subgroup.quotientMapOfLE inf_le_right z)
  have hi : Function.Injective f := by
    refine Quotient.ind' fun a => Quotient.ind' fun b => ?_
    intro e
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst e),
      QuotientGroup.eq.mp (congrArg Prod.snd e)⟩
  have he : Nat.card (G ⧸ (A ⊓ B : Subgroup G)) = Nat.card ((G ⧸ A) × (G ⧸ B)) := by
    rw [Nat.card_prod]
    refine le_antisymm Subgroup.index_inf_le ?_
    exact Nat.le_of_dvd Nat.card_pos (h.mul_dvd_of_dvd_of_dvd
      (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right))
  obtain ⟨z, hz⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi, he⟩).2
    (QuotientGroup.mk x, QuotientGroup.mk y)
  induction z using QuotientGroup.induction_on with
  | _ z =>
    have hx : z ∈ x • (A : Set G) := (mem_leftCoset_iff x).mpr
      (QuotientGroup.eq.mp (congrArg Prod.fst hz.symm))
    have hy : z ∈ y • (B : Set G) := (mem_leftCoset_iff y).mpr
      (QuotientGroup.eq.mp (congrArg Prod.snd hz.symm))
    exact Set.disjoint_left.mp hd hx hy

theorem IsPartition.not_coprime [Finite G] (P : IsPartition H g) {i j : ι}
    (h : i ≠ j) : ¬(H i).index.Coprime (H j).index :=
  not_coprime_of_disjoint (P.disjoint h)

theorem IsPartition.card_sum [Finite G] [Fintype ι] (P : IsPartition H g) :
    ∑ i, Nat.card (H i) = Nat.card G := by
  classical
  have hu : ⋃ i, g i • (H i : Set G) = Set.univ := by simpa using P.cover
  have hdis : Pairwise (fun i j => Disjoint (g i • (H i : Set G)) (g j • (H j : Set G))) :=
    fun _ _ h => P.disjoint h
  rw [← Set.ncard_univ, ← hu, Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) hdis,
    finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup (g i)).symm

theorem inv_index_eq [Finite G] (A : Subgroup G) :
    (A.index : ℚ)⁻¹ = (Nat.card A : ℚ) / Nat.card G := by
  have h : (A.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have h' : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp
  exact_mod_cast A.index_mul_card.symm

theorem IsPartition.mass [Finite G] [Fintype ι] (P : IsPartition H g) :
    ∑ i, ((H i).index : ℚ)⁻¹ = 1 := by
  simp_rw [inv_index_eq]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, P.card_sum, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end HerzogSchonheim
