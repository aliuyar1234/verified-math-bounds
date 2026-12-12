module

public import Rota.Doubled

/-! Interpretation of the paper's doubled normalization on the actual
matroid of each slot. This does not presume linear representability. -/

@[expose] public section
open Set Matroid
namespace Rota

variable {α : Type*} {n : ℕ}

noncomputable def onLabels (M : Matroid α) (f : Fin n → α) : RankFn (Fin n) where
  r X := ((M.comap f).eRk (X : Set (Fin n))).toNat
  bound X := by
    have le := (M.comap f).eRk_le_encard (X : Set (Fin n))
    rw [Set.encard_coe_eq_coe_finsetCard] at le
    exact (ENat.toNat_le_toNat le (by simp)).trans_eq (by simp)
  mono := by
    intro X Y h
    exact ENat.toNat_le_toNat ((M.comap f).eRk_mono (Finset.coe_subset.mpr h))
      (eRk_ne_top_iff.mpr ((M.comap f).isRkFinite_of_finite Y.finite_toSet))
  submod X Y := by
    let N := M.comap f
    have fin (s : Set (Fin n)) : N.eRk s ≠ ⊤ :=
      eRk_ne_top_iff.mpr (N.isRkFinite_of_finite (Set.toFinite _))
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,
      ENat.natCast_toNat (fin _),ENat.natCast_toNat (fin _),ENat.natCast_toNat (fin _),
      ENat.natCast_toNat (fin _),Finset.coe_union,Finset.coe_inter,add_comm]
    exact N.eRk_inter_add_eRk_union_le _ _

theorem onLabels_cast (M : Matroid α) (f : Fin n → α) (X : Finset (Fin n)) :
    ((onLabels M f).r X : ℕ∞) = M.eRk (f '' (X : Set (Fin n))) := by
  rw [← eRk_comap]
  exact ENat.natCast_toNat (eRk_ne_top_iff.mpr
    ((M.comap f).isRkFinite_of_finite X.finite_toSet))

def Capacity (M : Matroid α) (Q : Fin 5 → Matroid α) : Prop :=
  ∀ X : Set α, X.Finite → 2 * (M.eRk X).toNat ≤ ∑ j, ((Q j).eRk X).toNat

/-- Normalization for one independent row of five. Applying this independently
to the two incoming rows gives the two derangements of the residual problem. -/
theorem normalize_row {M : Matroid α} {Q : Fin 5 → Matroid α}
    (cap : Capacity M Q) (bound : ∀ j, (Q j).eRank ≤ 2)
    (b : Fin 5 → α) (inj : Function.Injective b) (hi : M.Indep (range b)) :
    ∃ a p : Equiv.Perm (Fin 5), ∀ j, p j ≠ j ∧
      (Q j).Indep {b (a j),b (a (p j))} := by
  let q := fun j => onLabels (Q j) b
  have two (j : Fin 5) (X : Finset (Fin 5)) : (q j).r X ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), onLabels_cast]
    exact ((Q j).eRk_le_eRank _).trans (bound j)
  have hc : ∀ X : Finset (Fin 5), 2 * X.card ≤ ∑ j, (q j).r X := by
    intro X
    have hh := cap (b '' (X : Set (Fin 5))) (X.finite_toSet.image b)
    have hind := hi.subset (image_subset_range b (X : Set (Fin 5)))
    rw [hind.eRk_eq_encard,inj.encard_image,encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast] at hh
    simpa only [q,onLabels,eRk_comap] using hh
  obtain ⟨a,p,hp⟩ := RankFn.normalized q two hc
  refine ⟨a,p,fun j => ⟨(hp j).1,?_⟩⟩
  have eq := onLabels_cast (Q j) b {a j,a (p j)}
  rw [show (onLabels (Q j) b).r {a j,a (p j)} = 2 from (hp j).2] at eq
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton] at eq
  apply ((Q j).isRkFinite_of_finite (Set.toFinite _)).indep_of_encard_le_eRk
  rw [← eq,encard_insert_of_notMem,encard_singleton]
  · exact le_rfl
  · exact fun h => (hp j).1 (a.injective (inj (mem_singleton_iff.mp h))).symm

end Rota
