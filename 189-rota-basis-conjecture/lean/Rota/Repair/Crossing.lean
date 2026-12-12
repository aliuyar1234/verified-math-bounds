import Rota.ParallelPair

/-! A donor entry can block at most one partner on a line. -/
namespace Rota.Reduction
open Set Matroid Initial Function

def atRow (p : Layout 5) (j i : Color) : Point := (i,p i j)

theorem at_mem (p : Layout 5) (j i : Color) : atRow p j i ∈ column p j := ⟨i,rfl⟩
theorem at_mem_row (p : Layout 5) (j i : Color) : atRow p j i ∈ row i := ⟨p i j,rfl⟩
theorem row_inj (p : Layout 5) (j : Color) : Injective (atRow p j) := fun _ _ e => congrArg Prod.fst e
theorem col_inj (p : Layout 5) (i : Color) : Injective (fun j => atRow p j i) :=
  fun _ _ e => (p i).injective (congrArg Prod.snd e)

def Cross (M : Board) (p : Layout 5) (y b c i j : Color) : Prop :=
  M.Indep {atRow p y i,atRow p y j,atRow p b j} ∨
  M.Indep {atRow p y i,atRow p y j,atRow p c i}

variable {M : Board} {p : Layout 5} {y b c i j : Color} {x z u : Point}

theorem third_on_line (h : Input M) (pair : M.Indep {x,z})
    (bad : ¬ M.Indep {x,z,u}) : u ∈ M.closure {x,z} := by
  by_contra out
  have yes := ((pair.notMem_closure_iff (h.ground _ (mem_singleton u))).mp out).1
  apply bad
  exact yes.subset (by grind)

theorem crossing_line (h : Input M) (q : Quality M p 4) (_by' : b ≠ y)
    (ij : i ≠ j) (fail : ¬ Cross M p y b c i j) :
    atRow p y i ∈ M.closure {atRow p y j,atRow p b j} ∧
    atRow p b j ∈ M.closure {atRow p y i,atRow p y j} ∧
    atRow p c i ∈ M.closure {atRow p y i,atRow p y j} := by
  have ne := (row_inj p y).ne ij
  have pair : M.Indep {atRow p y i,atRow p y j} := by
    refine q y _ (insert_subset_iff.mpr ⟨at_mem _ _ _,singleton_subset_iff.mpr (at_mem _ _ _)⟩) ?_
    rw [← (Set.toFinite _).cast_ncard_eq,ncard_pair ne]; decide
  have bj : M.Indep {atRow p y j,atRow p b j} := (h.2 j).subset
    (insert_subset_iff.mpr ⟨at_mem_row _ _ _,singleton_subset_iff.mpr (at_mem_row _ _ _)⟩)
  refine ⟨third_on_line h bj (fun hi => fail (.inl (hi.subset (by grind)))),
    third_on_line h pair (fun hi => fail (.inl hi)),third_on_line h pair (fun hi => fail (.inr hi))⟩

theorem unique_crossing (h : Input M) (q : Quality M p 4) (by' : b ≠ y)
    {c' i' : Color} (cy : c ≠ y) (cy' : c' ≠ y) (ij : i ≠ j) (ij' : i' ≠ j)
    (fail : ¬ Cross M p y b c i j) (fail' : ¬ Cross M p y b c' i' j) : c = c' := by
  obtain ⟨a,_,t⟩ := crossing_line h q by' ij fail
  obtain ⟨a',_,t'⟩ := crossing_line h q by' ij' fail'
  have eq : i = i' := by
    by_contra ii
    have ind : M.Indep {atRow p y j,atRow p y i,atRow p y i'} := by
      apply q y
      · simp [insert_subset_iff,at_mem]
      rw [← (Set.toFinite _).cast_ncard_eq]
      have size := (ncard_eq_three (s := {atRow p y j,atRow p y i,atRow p y i'})).mpr
        ⟨_,_,_,(row_inj p y).ne ij.symm,(row_inj p y).ne ij'.symm,(row_inj p y).ne ii,rfl⟩
      rw [size]; decide
    have sub : ({atRow p y j,atRow p y i,atRow p y i'} : Set Point) ⊆
        M.closure {atRow p y j,atRow p b j} := by
      have m := h.inside {atRow p y j,atRow p b j}
      grind
    have le := ind_le ind sub
    rw [rk_cl] at le
    have lb : 3 ≤ ({atRow p y j,atRow p y i,atRow p y i'} : Set Point).ncard :=
      (ncard_eq_three.mpr ⟨_,_,_,(row_inj p y).ne ij.symm,(row_inj p y).ne ij'.symm,
        (row_inj p y).ne ii,rfl⟩).ge
    have ub := M.eRk_le_encard {atRow p y j,atRow p b j}
    rw [← cast_rk,← (Set.toFinite _).cast_ncard_eq,ncard_pair ((col_inj p j).ne by'.symm),Nat.cast_le] at ub
    omega
  subst i'
  by_contra cc
  have ind : M.Indep {atRow p y i,atRow p c i,atRow p c' i} :=
    (h.2 i).subset (by simp [insert_subset_iff,at_mem_row])
  have sz : ({atRow p y i,atRow p c i,atRow p c' i} : Set Point).ncard = 3 :=
    ncard_eq_three.mpr ⟨_,_,_,(col_inj p i).ne cy.symm,(col_inj p i).ne cy'.symm,(col_inj p i).ne cc,rfl⟩
  have sub : ({atRow p y i,atRow p c i,atRow p c' i} : Set Point) ⊆ M.closure {atRow p y i,atRow p y j} := by
    have m := h.inside {atRow p y i,atRow p y j}
    grind
  have le := ind_le ind sub
  rw [sz,rk_cl] at le
  have ub := M.eRk_le_encard {atRow p y i,atRow p y j}
  rw [← cast_rk,← (Set.toFinite _).cast_ncard_eq,ncard_pair ((row_inj p y).ne ij),Nat.cast_le] at ub
  omega

theorem avoid_crossings (h : Input M) (q : Quality M p 4) (by' : b ≠ y)
    {H : Set Point} (few : (column p b ∩ H).ncard ≤ 2) (S : Set Color)
    (closed : ∀ i ∈ S, ∀ j ∈ S, M.closure {atRow p y i,atRow p y j} ⊆ H) :
    ∃ c, c ≠ y ∧ c ≠ b ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Cross M p y b c i j := by
  classical
  by_contra! contra
  let T : Set Color := univ \ {y,b}
  have fail (c) (hc : c ∈ T) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Cross M p y b c i j :=
    contra c (by grind) (by grind)
  choose! i hi j hj ne bad using fail
  have mf (c) (hc : c ∈ T) : atRow p b (j c) ∈ column p b ∩ H :=
    ⟨at_mem _ _ _,closed _ (hi c hc) _ (hj c hc) (crossing_line h q by' (ne c hc) (bad c hc)).2.1⟩
  have inj : InjOn (fun c => atRow p b (j c)) T := by
    intro c hc d hd eq
    have eq' := row_inj p b eq
    have yy := bad d hd
    rw [← eq'] at yy
    exact unique_crossing h q by' (by grind) (by grind) (ne c hc) (by rw [eq']; exact ne d hd) (bad c hc) yy
  have le := (ncard_le_ncard_of_injOn _ mf inj).trans few
  unfold T at le
  rw [ncard_sdiff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin,ncard_pair by'.symm] at le
  omega

end Rota.Reduction
