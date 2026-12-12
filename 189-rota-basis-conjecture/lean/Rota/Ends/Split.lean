import Rota.Ends.Shared
import Rota.Ends.Join

namespace Rota.Ends
open Set Initial Reduction Matroid Function

variable {M : Board} {H K T : Part} {Y Z : Row → Part} {e : Equiv.Perm Color}

theorem Parts.allocate (s : Parts M Y K T Z) :
    ∃ a : FourRows, (∀ i, range (a i) = Z i) ∧ Contribution M K T (groups a) := by
  obtain ⟨f,fi,eq⟩ := s.enumerate
  obtain ⟨a,rows,c⟩ := layout (s.window fi eq) (s.bases fi eq) (s.apart fi eq)
  exact ⟨a,fun i => (rows i).trans (eq i),c⟩

theorem point_case (step : Residual.FiniteCompletion) (h : Input M) (no : ¬ Shares M 2 3)
    (r : M.eRk H = 1) (sat : ∀ i, i < 3 → M.IsBasis (row (e i) ∩ H) H) :
    ∃ p, Solves M p := by
  let Y := front e
  let K := Y 0 ∩ H
  let Z (i) := Y i \ H
  have bases := front_bases h e
  have one (i) : (Y i ∩ H).encard = 1 := (front_sat sat i).eRk_eq_encard.symm.trans r
  choose z hz using fun i => encard_eq_one.mp (one i)
  have size (i) : (Z i).ncard = 4 := by
    have eq : Z i = Y i \ {z i} := by rw [← hz]; unfold Z; grind
    have mem : z i ∈ Y i := (show {z i} ⊆ Y i by rw [← hz]; exact inter_subset_left) rfl
    rw [eq,ncard_sdiff_singleton_of_mem mem,front_size]
  have span (i) : M.closure (Y i ∩ H) = M.closure H := (front_sat sat i).closure_eq_closure
  have ki : M.Indep K := (front_sat sat 0).indep
  have root : rk M K = 1 := by rw [rk_ind ki,show K = {z 0} from hz 0,ncard_singleton]
  have parts : Parts M Y K univ Z := by
    refine ⟨h,bases,separated e,by rw [root]; exact free_point h no e,ki,subset_univ _,
      Subset.antisymm (subset_univ _) (h.inside _),?_,fun _ => sdiff_subset,
      fun _ => subset_univ _,size,?_⟩
    · rw [root,rk,M.eRk_univ_eq,h.1]; rfl
    intro i
    exact ⟨Y i ∩ H,inter_subset_left,disjoint_left.mpr (fun x hx m => m.2 hx.2),
      by rw [hz,ncard_singleton,root],(span i).trans (span 0).symm⟩
  obtain ⟨a,rows,c⟩ := parts.allocate
  have singles (i) : M.closure (∅ ∪ {z i}) = M.closure K := by
    rw [empty_union,← hz,span]; exact (span 0).symm
  have inc (i) : z i ∈ M.closure K := by
    rw [← singles i]; exact h.inside _ (Or.inr rfl)
  have enough := combine h (small_in inc) (one_contribution singles) c
  apply finish_ready step h (e := e) (D := assemble a z)
  apply ready h _ bases
  · intro i
    rw [rows]
    change insert (z i) (Y i \ H) = Y i
    rw [← singleton_union,← hz,union_comm,sdiff_union_inter]
  simpa only [union_comm (small z _) (groups a _)] using enough

theorem hyper_case (step : Residual.FiniteCompletion) (h : Input M) (no : ¬ Shares M 2 3)
    (pt : ¬ Shares M 1 1) (r : M.eRk H = 4)
    (sat : ∀ i, i < 3 → M.IsBasis (row (e i) ∩ H) H) : ∃ p, Solves M p := by
  let Y := front e
  let T := M.closure H
  let Z (i) := Y i ∩ H
  have bases := front_bases h e
  have size (i) : (Z i).ncard = 4 := by
    rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq]
    exact (front_sat sat i).eRk_eq_encard.symm.trans r
  have one (i) : (Y i \ H).ncard = 1 := by
    have eq : Y i \ H = Y i \ Z i := by unfold Z; grind
    rw [eq,ncard_sdiff (show Z i ⊆ Y i from inter_subset_left),size,front_size]
  choose z hz using fun i => ncard_eq_one.mp (one i)
  have introY (i) : insert (z i) (Z i) = Y i := by
    rw [← singleton_union,← hz]; exact sdiff_union_inter _ _
  have sub (i) : Z i ⊆ T := inter_subset_right.trans (h.inside H)
  have root : rk M ∅ = 0 := by rw [rk_ind M.empty_indep,ncard_empty]
  have parts : Parts M Y ∅ T Z := by
    refine ⟨h,bases,separated e,by rw [root]; exact free_hyper h no pt e,M.empty_indep,
      empty_subset _,M.closure_closure _,?_,fun _ => inter_subset_left,sub,size,?_⟩
    · rw [root,rk_cl,rk,r]; rfl
    intro i
    exact ⟨∅,empty_subset _,by simp,by rw [root,ncard_empty],rfl⟩
  obtain ⟨a,rows,c⟩ := parts.allocate
  have singles (i) : M.closure (T ∪ {z i}) = M.closure univ := by
    apply same_span (subset_univ _)
    have inc : Y i ⊆ T ∪ {z i} := by
      rw [← introY]
      exact insert_subset_iff.mpr ⟨Or.inr rfl,(sub i).trans subset_union_left⟩
    have sz : rk M (Y i) = 5 := by rw [rk,(bases i).eRk_eq_eRank,h.1]; rfl
    exact (upper h _).trans (sz.ge.trans (rk_mono _ inc))
  have inc (i j) : a i j ∈ M.closure T := by
    rw [show M.closure T = T from M.closure_closure _]
    exact sub i ((rows i).subset (mem_range_self j))
  exact finish_ready step h (e := e) (ready h _ bases (fun i => by rw [rows,introY])
    (combine h (groups_in inc) c (one_contribution singles)))

theorem end_split_of_completion (step : Residual.FiniteCompletion) : EndSplit := by
  intro M h endcase
  by_cases mid : Shares M 2 3
  · exact middle step h mid
  by_cases pt : Shares M 1 1
  · obtain ⟨H,e,r,sat⟩ := pt
    exact point_case step h mid (r.elim id id) sat
  obtain ⟨H,e,r,sat⟩ := endcase
  rcases r with r|r
  · exact point_case step h mid r sat
  exact hyper_case step h mid pt r sat

end Rota.Ends
