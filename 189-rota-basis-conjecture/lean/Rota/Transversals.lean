import Rota.Selection

/-! Transfer from three selected triples of the board to the nine-label lemma. -/
namespace Rota.Reduction
open Set Matroid Initial Function

theorem enum {β : Type} [Finite β] [Nonempty β] {S : Set β} {n : ℕ} (size : S.ncard = n) :
    ∃ f : Fin n → β, BijOn f univ S := by
  classical
  obtain ⟨f,hf,_⟩ := extend_bij (α := Fin n) (B := S) (A := ∅)
    (by rw [Fintype.card_fin]; exact size) (f := fun _ => Classical.arbitrary _)
    (fun _ hx => hx.elim) (fun _ hx => hx.elim)
  exact ⟨f,hf⟩

theorem rk_union_gt {M : Board} {S T : Set Point} {k : ℕ}
    (a : rk M S = k) (b : rk M T = k) (ne : M.closure S ≠ M.closure T) :
    k < rk M (S ∪ T) := by
  by_contra! h
  exact ne ((same_span subset_union_left (h.trans a.ge)).trans
    (same_span subset_union_right (h.trans b.ge)).symm)

theorem Triples.transversals {M : Board} {A : Color → Set Point}
    (a : Triples A) (h : Input M) (hs : Sparse M)
    {g : Fin 3 → Color} (gi : Injective g) (diff : Injective fun i => M.closure (A (g i))) :
    ∃ b : Fin 3 → Fin 3 → Point, (∀ i, BijOn (b i) univ (A (g i))) ∧
      (∀ j, M.Indep (range fun i => b i j) ∧ rk M (range fun i => b i j) = 3) ∧
      Injective (fun j => M.closure (range fun i => b i j)) := by
  choose f hf using fun i => enum (a.size (g i))
  let F : Nine.Grid → Point := fun x => f x.1 x.2
  have fr (i : Fin 3) : F '' row i = A (g i) := by
    rw [row,← range_comp]
    exact (image_univ.symm.trans (hf i).image_eq)
  have frow (i j) : (f i j).1 = g i :=
    mem_row_iff.mp (a.rows _ ((hf i).mapsTo (mem_univ j)))
  have fi : Injective F := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    change f i j = f k l at e
    have eq := gi ((frow i j).symm.trans ((congrArg Prod.fst e).trans (frow k l)))
    subst k
    exact congrArg (Prod.mk i) (injOn_univ.mp (hf i).injOn e)
  let N := M.comap F
  have rows (i : Fin 3) : N.Indep (row i) := by
    apply comap_indep_iff.mpr
    refine ⟨?_,fi.injOn⟩
    rw [fr]; exact (h.2 _).subset (a.rows _)
  have eq (s) : Nine.rank N s = rk M (F '' Nine.cells s) := by
    rw [Nine.rank,rk,show N = M.comap F from rfl, eRk_comap]
  have two (s) (i j : Fin 3) (ij : i ≠ j) (c : Nine.cells s = row i ∪ row j) :
      4 ≤ Nine.rank N s := by
    rw [eq,c,image_union,fr,fr]
    exact rk_union_gt (a.plane h _) (a.plane h _) (diff.ne ij)
  have dist : Nine.Distinct (Nine.rank N) := by
    refine ⟨two 63 0 1 (by decide) ?_,two 455 0 2 (by decide) ?_,
      two 504 1 2 (by decide) ?_,?_⟩
    · ext x; simp only [Nine.cells,mem_ofPred_eq,mem_union,mem_row_iff]
      revert x; decide
    · ext x; simp only [Nine.cells,mem_ofPred_eq,mem_union,mem_row_iff]
      revert x; decide
    · ext x; simp only [Nine.cells,mem_ofPred_eq,mem_union,mem_row_iff]
      revert x; decide
    intro s _ e₁ e₂ lo hi
    let H := F '' Nine.cells s
    have hit (i : Fin 3) : Nine.ct s i.val ≤ (A (g i) ∩ H).ncard := by
      have sub : F '' (Nine.cells s ∩ row i) ⊆ A (g i) ∩ H := by
        rw [← fr]
        exact subset_inter (image_mono inter_subset_right) (image_mono inter_subset_left)
      have hc := ncard_le_ncard sub
      rw [ncard_image_of_injective _ fi,← Nat.cast_le (α := ℕ∞),
        (Set.toFinite _).cast_ncard_eq,Nine.enc_row_cells,Nat.cast_le] at hc
      exact hc
    rw [eq]
    by_contra! lt
    exact a.no_three h hs (gi.ne (by decide : (0 : Fin 3) ≠ 1)) (gi.ne (by decide : (0 : Fin 3) ≠ 2))
      (gi.ne (by decide)) lo (by omega) (Nat.le_of_lt_succ lt) (hit 0)
      (by rw [e₁]; exact hit 1) (by rw [e₁,e₂]; exact hit 2)
  obtain ⟨p,hp,pair⟩ := Nine.three_planes rows dist
  let C := fun j => F '' column p j
  have ind (j) : M.Indep (C j) := (comap_indep_iff.mp (hp j)).1
  have r (j) : rk M (C j) = 3 := by
    rw [rk_ind (ind j),← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq]
    unfold C
    rw [fi.encard_image,column_size]
  refine ⟨fun i j => f i (p i j),?_,?_,?_⟩
  · intro i
    exact (hf i).comp (show BijOn (p i) univ univ from
      ⟨mapsTo_univ _ _,(p i).injective.injOn,by simpa using (p i).surjective⟩)
  · intro j
    have hh := And.intro (ind j) (r j)
    simp only [C,column,← range_comp] at hh
    exact hh
  intro i j he
  by_contra ij
  have h4 := pair i j ij
  rw [show N = M.comap F from rfl,eRk_comap,image_union,← cast_rk] at h4
  have ge : 4 ≤ rk M (C i ∪ C j) := by exact_mod_cast h4
  have he' : M.closure (C i) = M.closure (C j) := by
    simp only [C,column,← range_comp]; exact he
  have sub : C i ∪ C j ⊆ M.closure (C j) :=
    union_subset ((h.inside _).trans he'.subset) (h.inside _)
  have bad := ge.trans (rk_mono _ sub)
  rw [rk_cl,r] at bad
  omega

end Rota.Reduction
