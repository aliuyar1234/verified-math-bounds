import Rota.Progress

/-! Transfer the sparse hypothesis from an arbitrary matroid to the labelled occurrences. -/
namespace Rota
open Set Matroid Reduction

variable {α : Type*} {M : Matroid α}

/-- No three of the given bases contain bases of a common set of rank one through four. -/
def NoSharedTriple (M : Matroid α) (A : Fin 5 → Set α) : Prop :=
  ∀ (H : Set α) (e : Equiv.Perm (Fin 5)), 1 ≤ M.eRk H → M.eRk H ≤ 4 →
    (∀ i, i < 3 → M.IsBasis (A (e i) ∩ H) H) → False

theorem sparse_pullback {A : Fin 5 → Set α} (ha : ∀ i, M.IsBase (A i))
    (hs : NoSharedTriple M A) {f : Cell 5 → α} (he : ∀ i, f '' row i = A i) :
    Sparse (M.comap f) := by
  have ground : ∀ S, f '' S ⊆ M.E := by
    rintro S _ ⟨⟨i,j⟩,_,rfl⟩
    exact (ha i).subset_ground (by rw [← he]; exact mem_image_of_mem _ ⟨j,rfl⟩)
  have no (H : Set (Cell 5)) (e : Equiv.Perm (Fin 5)) (lo : 1 ≤ (M.comap f).eRk H)
      (hi : (M.comap f).eRk H ≤ 4)
      (sat : ∀ i, i < 3 → (M.comap f).IsBasis (row (e i) ∩ H) H) : False := by
    rw [eRk_comap] at lo hi
    apply hs (f '' H) e lo hi
    intro i lt
    have ind := (ha (e i)).indep.subset (inter_subset_left (t := f '' H))
    have fin := ((Set.toFinite H).image f).subset (inter_subset_right (s := A (e i)))
    apply (isBasis_iff_indep_encard_eq_of_finite fin (ground H)).mpr
    refine ⟨inter_subset_right,ind,le_antisymm (ind.encard_le_eRk_of_subset inter_subset_right) ?_⟩
    have sub : f '' (row (e i) ∩ H) ⊆ A (e i) ∩ f '' H := by
      rw [← he]; exact image_inter_subset _ _ _
    rw [← eRk_comap,(sat i lt).eRk_eq_encard,← (comap_indep_iff.mp (sat i lt).indep).2.encard_image]
    exact encard_le_encard sub
  constructor
  · rintro ⟨H,e,r,sat⟩
    rcases r with r|r <;> exact no H e (by simp [r]) (by simp [r]) sat
  rintro ⟨H,e,r,sat⟩
  rcases r with r|r <;> exact no H e (by rw [r]; decide) (by rw [r]; decide) sat

theorem rank_five_sparse (hr : M.eRank = 5) (A : Fin 5 → Set α) (ha : ∀ i, M.IsBase (A i))
    (hs : NoSharedTriple M A) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, BijOn (b i) univ (A i)) ∧
      ∀ j, M.IsBase (range fun i => b i j) := by
  choose b hi hb using fun i => enumerate_base (n := 5) hr (ha i)
  let f : Cell 5 → α := fun x => b x.1 x.2
  have hf : ∀ i, InjOn f (row i) := by
    rintro i _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ e
    exact congrArg (Prod.mk i) (hi i e)
  have he : ∀ i, f '' row i = A i := by
    intro i
    rw [row, ← range_comp]
    exact hb i
  have inp : Input (M.comap f) := pullback hr f hf (fun i => (he i).symm ▸ ha i) (by decide)
  obtain ⟨p,hp⟩ := sparse_square inp (sparse_pullback ha hs he)
  refine ⟨fun i j => b i (p i j), fun i => ?_, fun j => ?_⟩
  · change BijOn (b i ∘ p i) univ (A i)
    rw [← hb, ← (p i).surjective.range_comp (b i)]
    simpa only [image_univ] using ((hi i).comp (p i).injective).injOn (s := univ) |>.bijOn_image
  have H := image_column_base hr f hp j
  rw [column, ← range_comp] at H
  exact H

end Rota
