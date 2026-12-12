import Rota
import Rota.RankSums

open Set Matroid
namespace Rota.Prefix
open Split
variable {α : Type*}

theorem schedule {U V : Matroid α} (hu : U.eRank = 3) (hv : V.eRank = 2)
    {X Y : Fin 3 → Set α} (hx : ∀ i, U.IsBase (X i)) (hy : ∀ i, V.IsBase (Y i)) :
    ∃ (D : Fin 3 → Fin 5 → α) (P Q : Fin 5 → Set α),
      (∀ i, range (D i) = X i ∪ Y i) ∧ (∀ j, range (fun i => D i j) = P j ∪ Q j) ∧
      Covers U P ∧ Covers V Q ∧ (∀ j, P j ⊆ U.E) ∧ (∀ j, Q j ⊆ V.E) := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := triples hu (hx 0) (hx 1) (hx 2)
  obtain ⟨x,y,u,v,s,t,hA,hB,hC,xt,yu,vs⟩ := three_pairs hv (hy 0) (hy 1) (hy 2)
  let D := three (five (a 0) (a 1) (a 2) x y)
                 (five (b 0) (b 1) v (b 2) u)
                 (five (c 0) (c 1) s t (c 2))
  let P := five ({a 0,b 0,c 0} : Set α) {a 1,b 1,c 1} {a 2} {b 2} {c 2}
  let Q := five (∅ : Set α) ∅ {v,s} {x,t} {y,u}
  refine ⟨D,P,Q,?_,?_,?_,?_,?_,?_⟩
  · rw [range3] at ha hb hc
    intro i
    rw [range5]
    fin_cases i <;> norm_num [D,three,five,← ha,← hb,← hc,hA,hB,hC] <;>
      ext z <;> simp only [mem_insert_iff,mem_singleton_iff] <;> grind
  · intro j
    rw [range3]
    fin_cases j <;> ext z <;> norm_num [D,P,Q,three,five] <;> grind
  · refine .inl ⟨h 0,h 1,?_⟩
    change U.IsBase ({a 2} ∪ {b 2} ∪ {c 2})
    convert h 2 using 1
    ext z; simp; grind
  · exact .inr ⟨vs,xt,yu⟩
  · intro j
    fin_cases j
    · exact (h 0).subset_ground
    · exact (h 1).subset_ground
    · exact singleton_subset_iff.mpr ((h 2).subset_ground (by simp))
    · exact singleton_subset_iff.mpr ((h 2).subset_ground (by simp))
    · exact singleton_subset_iff.mpr ((h 2).subset_ground (by simp))
  · intro j
    fin_cases j
    · exact empty_subset _
    · exact empty_subset _
    · exact vs.subset_ground
    · exact xt.subset_ground
    · exact yu.subset_ground

/-- A prefix whose five residual matroids satisfy the capacity bound on
every finite subset of the ambient ground type. -/
def Ready (M : Matroid α) (A : Fin 3 → Set α) (D : Fin 3 → Fin 5 → α) : Prop :=
  (∀ i, BijOn (D i) univ (A i)) ∧
  (∀ j, M.Indep (range fun i => D i j) ∧ (range fun i => D i j).encard = 3) ∧
  (∀ j, (M ／ (range fun i => D i j)).eRank = 2) ∧
  Capacity M (fun j => M ／ (range fun i => D i j))

variable {M : Matroid α} {H : Set α}

theorem ready_of_enough (hr : M.eRank = 5) {A : Fin 3 → Set α} (ha : ∀ i, M.IsBase (A i))
    {D : Fin 3 → Fin 5 → α} (hs : ∀ i, range (D i) = A i)
    (h : Enough M (fun j => range (fun i => D i j))) : Ready M A D := by
  have hc := three_indep (b := D) h
  refine ⟨fun i => ?_, hc, fun j => rank_two hr (hc j).1 (hc j).2,
    to_capacity h (fun j => (hc j).1) (fun j => (hc j).2)⟩
  have hi := injective_of_base (n := 5) hr (show M.IsBase (range (D i)) by rw [hs]; exact ha _)
  rw [← hs,← image_univ]
  exact hi.injOn.bijOn_image

/-- Three given rows fill a shared rank-two or rank-three set.
The remaining rows need not be known when this placement is chosen. -/
theorem common_prefix (hr : M.eRank = 5) (A : Fin 3 → Set α) (ha : ∀ i, M.IsBase (A i))
    (hH : M.eRk H = 2 ∨ M.eRk H = 3) (sat : ∀ i, M.IsBasis (A i ∩ H) H) :
    ∃ D, Ready M A D := by
  let U := M ↾ H
  let V := M ／ H
  let X (i : Fin 3) := A i ∩ H
  let Y (i : Fin 3) := A i \ H
  have hx : ∀ i, U.IsBase (X i) := fun i => (sat i).isBase_restrict
  have hy : ∀ i, V.IsBase (Y i) := fun i => split_base (ha i) (sat i)
  have he : U.eRank = M.eRk H := M.eRank_restrict H
  have sum : V.eRank + U.eRank = 5 := by
    rw [← (hy 0).encard_eq_eRank,← (hx 0).encard_eq_eRank,
      encard_sdiff_add_encard_inter,(ha 0).encard_eq_eRank,hr]
  have span : ∀ B, V.IsBase B → M.eRk (H ∪ B) = 5 := by
    intro B hB
    have hh := (sat 0).contract_indep_iff.mp hB.indep
    have sub : B ∪ X 0 ⊆ H ∪ B := union_subset subset_union_right
      ((sat 0).subset.trans subset_union_left)
    apply le_antisymm ((M.eRk_le_eRank _).trans hr.le)
    have h5 : (B ∪ X 0).encard = 5 := by
      rw [encard_union_eq (hh.2.symm.mono_right (sat 0).subset),
        hB.encard_eq_eRank,(hx 0).encard_eq_eRank,sum]
    exact h5.ge.trans (hh.1.encard_le_eRk_of_subset sub)
  have : M.RankFinite := (M.eRank_ne_top_iff).mp (by rw [hr]; decide)
  rcases hH with hu|hu
  · have u := he.trans hu
    have v : V.eRank = 3 := by
      rw [u] at sum
      exact (ENat.addLECancellable_of_lt_top (show (2 : ℕ∞) < ⊤ by decide)).inj_left.mp
        (show V.eRank + 2 = 3 + 2 by rw [sum]; rfl)
    obtain ⟨D,P,Q,hd,he,hp,hq,_,hs⟩ := schedule v u hy hx
    refine ⟨D,ready_of_enough hr ha (fun i => ?_) ?_⟩
    · rw [hd]; exact sdiff_union_inter _ _
    · have eq : (fun j => range (fun i => D i j)) = fun j => Q j ∪ P j :=
        funext fun j => (he j).trans (union_comm _ _)
      rw [eq]
      exact split_capacity hr (sat 0).subset_ground hs hq hp span
  · have u := he.trans hu
    have v : V.eRank = 2 := by
      rw [u] at sum
      exact (ENat.addLECancellable_of_lt_top (show (3 : ℕ∞) < ⊤ by decide)).inj_left.mp
        (show V.eRank + 3 = 2 + 3 by rw [sum]; rfl)
    obtain ⟨D,P,Q,hd,he,hp,hq,hs,_⟩ := schedule u v hx hy
    refine ⟨D,ready_of_enough hr ha (fun i => ?_) ?_⟩
    · rw [hd,union_comm]; exact sdiff_union_inter _ _
    · rw [funext he]
      exact split_capacity hr (sat 0).subset_ground hs hp hq span

end Rota.Prefix
