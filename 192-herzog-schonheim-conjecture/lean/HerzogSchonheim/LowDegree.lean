module

public import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Nilpotent

/-! # Small permutation quotients force a normal step of index two or three -/

public section
namespace HerzogSchonheim

variable {G : Type*} [Group G] [Finite G]

theorem low_degree_step (H : Subgroup G) (hH : H ≠ ⊤) (hd : H.index ≤ 4) :
    ∃ N : Subgroup G, N.Normal ∧ N.index.Prime ∧ N.index ≤ 3 := by
  let f := MulAction.toPermHom G (G ⧸ H)
  have hcard : Nat.card f.range = H.normalCore.index := by
    rw [H.normalCore_eq_ker, Subgroup.index_ker]
  have hlt : 1 < Nat.card f.range := by
    rw [hcard]
    exact Subgroup.one_lt_index_of_ne_top (fun ht => hH (top_unique (ht ▸ H.normalCore_le)))
  let := Fintype.ofFinite f.range
  have : Nontrivial f.range := Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Nat.card_eq_fintype_card] using hlt)
  have : Group.IsSolvable (Equiv.Perm (G ⧸ H)) := Equiv.Perm.isSolvable hd
  let B := commutator f.range
  have ht : B ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial f.range).ne
  have hB := Subgroup.one_lt_index_of_ne_top ht
  have : IsMulCommutative (f.range ⧸ B) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hB.ne'
  obtain ⟨K, he, hk⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (G := f.range ⧸ B) hpd
  let π := (QuotientGroup.mk' B).comp f.rangeRestrict
  have hs : Function.Surjective π :=
    (QuotientGroup.mk'_surjective B).comp f.rangeRestrict_surjective
  refine ⟨K.comap π, inferInstance, ?_⟩
  rw [Subgroup.index_comap_of_surjective K hs, he]
  have hpr : p ∣ H.normalCore.index := hcard ▸ hpd.trans B.index_dvd_card
  have hu := hp.dvd_factorial.mp (hpr.trans H.index_normalCore_dvd_factorial_index)
  have h4 : p ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
  exact ⟨hp, by omega⟩

end HerzogSchonheim
