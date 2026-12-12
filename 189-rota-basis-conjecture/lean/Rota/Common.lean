import Rota.Join

open Set Matroid
namespace Rota

variable {α : Type*} {M : Matroid α} {H S : Set α}

theorem split_base (h : M.IsBase S) (hH : M.IsBasis (S ∩ H) H) :
    (M ／ H).IsBase (S \ H) := by
  have hi : (M ／ H).Indep (S \ H) := by
    rw [hH.contract_indep_iff,sdiff_union_inter]
    exact ⟨h.indep, disjoint_sdiff_right⟩
  apply hi.isBase_of_forall_insert
  rintro e ⟨he,hne⟩ hind
  rw [contract_ground] at he
  rw [hH.contract_indep_iff,insert_union,sdiff_union_inter] at hind
  have hsub := h.eq_of_subset_indep hind.1 (subset_insert _ _)
  exact hne ⟨hsub.symm ▸ mem_insert _ _,he.2⟩

/-- All five rows saturate the same set of rank two or three. The set may
itself be a flat, but closedness is unnecessary. -/
theorem rank_five_common (hr : M.eRank = 5)
    (A : Fin 5 → Set α) (ha : ∀ i, M.IsBase (A i))
    (hH : M.eRk H = 2 ∨ M.eRk H = 3) (sat : ∀ i, M.IsBasis (A i ∩ H) H) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, BijOn (b i) univ (A i)) ∧
      ∀ j, M.IsBase (range fun i => b i j) := by
  let U := M ↾ H
  let V := M ／ H
  let X (i : Fin 5) := A i ∩ H
  let Y (i : Fin 5) := A i \ H
  have hx : ∀ i, U.IsBase (X i) := fun i => (sat i).isBase_restrict
  have hy : ∀ i, V.IsBase (Y i) := fun i => split_base (ha i) (sat i)
  have he : U.eRank = M.eRk H := M.eRank_restrict H
  have sum : V.eRank + U.eRank = 5 := by
    rw [← (hy 0).encard_eq_eRank,← (hx 0).encard_eq_eRank,
      encard_sdiff_add_encard_inter,(ha 0).encard_eq_eRank,hr]
  have join : ∀ B C, V.IsBase B → U.IsBase C → M.IsBase (B ∪ C) := by
    intro B C hb hc
    have hc' : M.IsBasis C H := (isBase_restrict_iff (sat 0).subset_ground).mp hc
    have hh := hc'.contract_indep_iff.mp hb.indep
    have sz : (B ∪ C).encard = 5 := by
      rw [encard_union_eq (hh.2.symm.mono_right hc'.subset),hb.encard_eq_eRank,
        hc.encard_eq_eRank,sum]
    exact hh.1.isBase_of_eRk_ge (finite_of_encard_eq_coe (k := 5) sz)
      (by rw [hh.1.eRk_eq_encard,sz,hr])
  rcases hH with hu|hu
  · have u := he.trans hu
    have v : V.eRank = 3 := by
      rw [u] at sum
      exact (ENat.addLECancellable_of_lt_top (show (2 : ℕ∞) < ⊤ by decide)).inj_left.mp
        (show V.eRank + 2 = 3 + 2 by rw [sum]; rfl)
    obtain ⟨b,hb,hc⟩ := Split.join M V U hr v u join Y X hy hx
    refine ⟨b,fun i => ?_,hc⟩
    simpa only [X,Y,sdiff_union_inter] using hb i
  · have u := he.trans hu
    have v : V.eRank = 2 := by
      rw [u] at sum
      exact (ENat.addLECancellable_of_lt_top (show (3 : ℕ∞) < ⊤ by decide)).inj_left.mp
        (show V.eRank + 3 = 2 + 3 by rw [sum]; rfl)
    obtain ⟨b,hb,hc⟩ := Split.join M U V hr u v
      (fun B C hB hC => by rw [union_comm]; exact join C B hC hB) X Y hx hy
    refine ⟨b,fun i => ?_,hc⟩
    have h := hb i
    rw [union_comm] at h
    simpa only [X,Y,sdiff_union_inter] using h

end Rota
