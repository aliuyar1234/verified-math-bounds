module

public import Rota.Capacity
public import Mathlib.Algebra.BigOperators.Fin

/-! A condition on a three-row prefix that suffices to obtain the capacity
inequality for every possible pair of future rows. -/
@[expose] public section

open Set Matroid
namespace Rota.Prefix

variable {α : Type*}

noncomputable def rk (M : Matroid α) (X : Set α) := (M.eRk X).toNat

/-- Two intact triples and the pieces of the third, or three intact pairs. -/
def Covers (N : Matroid α) (u : Fin 5 → Set α) : Prop :=
  (N.IsBase (u 0) ∧ N.IsBase (u 1) ∧ N.IsBase (u 2 ∪ u 3 ∪ u 4)) ∨
  (N.IsBase (u 2) ∧ N.IsBase (u 3) ∧ N.IsBase (u 4))

def Enough (M : Matroid α) (F : Fin 5 → Set α) : Prop :=
  ∀ X, 15 + 2 * rk M X ≤ ∑ j, rk M (X ∪ F j)

variable {M N : Matroid α} {U V X H : Set α}

section Finite
variable [M.RankFinite]

theorem cast_rk (M : Matroid α) [M.RankFinite] (X : Set α) :
    (rk M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr (RankFinite.isRkFinite X))

theorem mono (M : Matroid α) [M.RankFinite] (h : U ⊆ V) : rk M U ≤ rk M V := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rk,cast_rk]
  exact M.eRk_mono h

theorem submod (M : Matroid α) [M.RankFinite] (U V : Set α) :
    rk M (U ∩ V) + rk M (U ∪ V) ≤ rk M U + rk M V := by
  rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,cast_rk,cast_rk,cast_rk,cast_rk]
  exact M.eRk_inter_add_eRk_union_le U V

theorem unite (M : Matroid α) [M.RankFinite] (X U V : Set α) :
    rk M X + rk M (X ∪ (U ∪ V)) ≤ rk M (X ∪ U) + rk M (X ∪ V) := by
  have h := submod M (X ∪ U) (X ∪ V)
  rw [← union_union_distrib_left] at h
  exact (Nat.add_le_add_right (mono M (subset_inter subset_union_left subset_union_left)) _).trans h

theorem contribution {u : Fin 5 → Set α} (hu : Covers N u) {k : ℕ}
    (span : ∀ B, N.IsBase B → rk M (X ∪ B) = k) :
    3*k + 2*rk M X ≤ ∑ j, rk M (X ∪ u j) := by
  have sum (f : Fin 5 → ℕ) : ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
    simp [Fin.sum_univ_succ]
  rw [sum]
  rcases hu with ⟨h0,h1,h2⟩|⟨h2,h3,h4⟩
  · have t := unite M X (u 2 ∪ u 3) (u 4)
    rw [span _ h2] at t
    rw [span _ h0,span _ h1]
    have := unite M X (u 2) (u 3)
    omega
  · rw [span _ h2,span _ h3,span _ h4]
    have h := mono M (show X ⊆ X ∪ u 0 from subset_union_left)
    have := mono M (show X ⊆ X ∪ u 1 from subset_union_left)
    omega

theorem column_bound (M : Matroid α) [M.RankFinite] (X : Set α) (V : Set α) (h : U ⊆ H) :
    rk M (X ∪ U) + rk M (X ∪ H ∪ V) ≤ rk M (X ∪ (U ∪ V)) + rk M (X ∪ H) := by
  have le : X ∪ U ⊆ (X ∪ (U ∪ V)) ∩ (X ∪ H) := by grind
  have eq : X ∪ (U ∪ V) ∪ (X ∪ H) = X ∪ H ∪ V := by grind
  have t := submod M (X ∪ (U ∪ V)) (X ∪ H)
  rw [eq] at t
  exact (Nat.add_le_add_right (mono M le) _).trans t

theorem split_capacity (hr : M.eRank = 5) (hg : H ⊆ M.E)
    {u v : Fin 5 → Set α} (inside : ∀ i, u i ⊆ H)
    (hu : Covers (M ↾ H) u) (hv : Covers (M ／ H) v)
    (merge : ∀ B, (M ／ H).IsBase B → M.eRk (H ∪ B) = 5) :
    Enough M (fun j => u j ∪ v j) := by
  intro X
  have h1 : 3*rk M (X ∪ H) + 2*rk M X ≤ ∑ j, rk M (X ∪ u j) := by
    apply contribution hu
    intro B hB
    have e := ((isBase_restrict_iff hg).mp hB).eRk_eq_eRk_union X
    unfold rk
    rw [union_comm X B,union_comm X H,e]
  have h2 : 3*5 + 2*rk M (X ∪ H) ≤ ∑ j, rk M (X ∪ H ∪ v j) := by
    apply contribution hv
    intro B hB
    have he : M.eRk (X ∪ H ∪ B) = 5 := by
      apply le_antisymm ((M.eRk_le_eRank _).trans hr.le)
      rw [← merge B hB]
      exact M.eRk_mono (by grind)
    rw [rk,he]; rfl
  have h3 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => column_bound M X (v j) (inside j))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h3
  change 15 + 2 * rk M X ≤ ∑ j, rk M (X ∪ (u j ∪ v j))
  omega

end Finite

theorem three_indep {b : Fin 3 → Fin 5 → α} (H : Enough M (fun j => range (fun i : Fin 3 => b i j)))
    (j : Fin 5) : M.Indep (range (fun i : Fin 3 => b i j)) ∧
        (range (fun i : Fin 3 => b i j)).encard = 3 := by
  let F (k : Fin 5) := range (fun i : Fin 3 => b i k)
  have hc (k) : (F k).encard ≤ 3 := by
    have h := encard_image_le (fun i : Fin 3 => b i k) univ
    rw [image_univ,encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at h
    exact h
  have hr (k) : M.eRk (F k) ≤ 3 := (M.eRk_le_encard _).trans (hc k)
  have hle (k) : rk M (F k) ≤ 3 :=
    ENat.toNat_le_toNat (hr k) (by decide)
  have he : (∑ k, rk M (F k)) = ∑ _ : Fin 5, (3:ℕ) := by
    apply le_antisymm (Finset.sum_le_sum (fun k _ => hle k))
    have h := H ∅
    simpa [rk,F] using h
  have hh := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp he j (Finset.mem_univ _)
  have e : M.eRk (F j) = 3 := by
    rw [← ENat.natCast_toNat (ne_of_lt ((hr j).trans_lt (by decide)))]
    exact_mod_cast (show (M.eRk (F j)).toNat = 3 from hh)
  have ei : M.Indep (F j) :=
    (M.isRkFinite_of_finite (finite_range _)).indep_of_encard_le_eRk ((hc j).trans e.ge)
  exact ⟨ei,ei.eRk_eq_encard.symm.trans e⟩

theorem remove_prefix (hi : M.Indep U) (hc : U.encard = 3) (X : Set α) (hx : X.Finite) :
    rk M (X ∪ U) ≤ ((M ／ U).eRk X).toNat + 3 := by
  obtain ⟨J,hJ,hUJ⟩ := hi.subset_isBasis'_of_subset (show U ⊆ X ∪ U from subset_union_right)
  have hsub : J \ U ⊆ X := by have := hJ.subset; grind
  have hind : (M ／ U).Indep (J \ U) := hi.contract_indep_iff.mpr
    ⟨disjoint_sdiff_left,by rw [sdiff_union_of_subset hUJ]; exact hJ.indep⟩
  have he := hind.encard_le_eRk_of_subset hsub
  have hf := (M ／ U).isRkFinite_of_finite hx
  have h : M.eRk (X ∪ U) ≤ (M ／ U).eRk X + 3 := by
    rw [hJ.eRk_eq_encard,← encard_sdiff_add_encard_of_subset hUJ,hc]
    exact add_le_add_left he _
  have hn := hf.eRk_lt_top.ne
  have h' := ENat.toNat_le_toNat h (WithTop.add_ne_top.mpr ⟨hn,by decide⟩)
  rw [ENat.toNat_add hn (by decide)] at h'
  exact h'

theorem rank_two (hr : M.eRank = 5) (hi : M.Indep U) (hc : U.encard = 3) :
    (M ／ U).eRank = 2 := by
  obtain ⟨B,hB⟩ := (M ／ U).exists_isBase
  obtain ⟨hb,hd⟩ := hi.contract_isBase_iff.mp hB
  have eq := hb.encard_eq_eRank.trans hr
  rw [encard_union_eq hd,hB.encard_eq_eRank,hc] at eq
  exact (ENat.addLECancellable_of_lt_top (show (3 : ℕ∞) < ⊤ by decide)).inj_left.mp
    (show (M ／ U).eRank + 3 = 2 + 3 by rw [eq]; rfl)

theorem to_capacity {F : Fin 5 → Set α} (h : Enough M F)
    (hi : ∀ i, M.Indep (F i)) (hc : ∀ i, (F i).encard = 3) :
    Capacity M (fun j => M ／ F j) := by
  intro X hx
  have k := Finset.sum_le_sum (s := Finset.univ) (fun j _ => remove_prefix (hi j) (hc j) X hx)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at k
  have := h X
  unfold rk at *
  change 2 * (M.eRk X).toNat ≤ ∑ j, ((M ／ F j).eRk X).toNat
  omega

end Rota.Prefix
