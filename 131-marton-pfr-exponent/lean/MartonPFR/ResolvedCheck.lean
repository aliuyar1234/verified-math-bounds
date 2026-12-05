import MartonPFR.ResolvedRows

namespace MartonPFR.Certificate

private def fitted (m : Array Nat) (width : Nat) (r : SparseRow) (k : Nat) {v : RowContext}
    (e : ProvenRow v) : Bool :=
  r.all (fun p => p.1<width) && decide (0<k) && sameRow (scaledRow k (rescaleS (mappedRow m r))) e.raw

private def fittedList {v : RowContext} (m : Array Nat) (width : Nat) :
    List SparseRow → List Nat → List (ProvenRow v) → Bool
  | [], [], [] => true
  | r::rs, k::ks, f::fs => fitted m width r k f && fittedList m width rs ks fs
  | _, _, _ => false

private theorem fittedAt {v : RowContext} (m : Array Nat) (width : Nat) (rs : List SparseRow) (ks : List Nat)
    (fs : List (ProvenRow v)) (h : fittedList m width rs ks fs=true) (i : Nat) (r : SparseRow)
    (hr : rs[i]?=some r) : ∃ k f, ks[i]?=some k ∧ fs[i]?=some f ∧ fitted m width r k f=true := by
  induction rs generalizing ks fs i with
  | nil => simp at hr
  | cons a rs ih =>
    cases ks with
    | nil => simp [fittedList] at h
    | cons b ks =>
      cases fs with
      | nil => simp [fittedList] at h
      | cons c fs =>
        obtain ⟨hc,ht⟩ : fitted m width a b c=true ∧ fittedList m width rs ks fs=true := by
          simpa only [fittedList,Bool.and_eq_true] using h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hr
          exact ⟨b,c,rfl,rfl,hr ▸ hc⟩
        | succ i =>
          exact ih ks fs ht i (by simpa using hr)

def MatrixReplay.checkResolved {v : RowContext} (q : MatrixReplay) (rows : Array SparseRow) (width : Nat)
    (data : Array (ProvenRow v)) : Bool :=
  match rows.toList, q.factors.toList, data.toList with
  | r::rs, _::ks, _::fs => decide (q.map.size=width) && r.all (fun p => p.1<width) &&
      sameRow (rescaleS (mappedRow q.map r)) q.target && fittedList q.map width rs ks fs
  | _,_,_ => false

theorem MatrixReplay.checkedResolved {v : RowContext} (q : MatrixReplay) (rows : Array SparseRow) (width : Nat)
    (data : Array (ProvenRow v)) (h : q.checkResolved rows width data=true) :
    q.sharedCheck rows width (resolvedTerms data) := by
  cases E : rows.toList with
  | nil => simp [checkResolved,E] at h
  | cons r rs =>
    cases K : q.factors.toList with
    | nil => simp [checkResolved,E,K] at h
    | cons k ks =>
      cases F : data.toList with
      | nil => simp [checkResolved,E,K,F] at h
      | cons f fs =>
        simp only [checkResolved,E,K,F,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨sz,ar⟩,eqn⟩,rest⟩ := h
        have len := congrArg List.length E
        simp only [Array.length_toList,List.length_cons] at len
        refine ⟨sz,by omega,?_⟩
        intro i
        let row := rows[i]
        have A : (r::rs)[i.val]?=some row := by
          rw [← E]
          simp [row,Fin.getElem_fin,i.isLt]
        cases I : i.val with
        | zero =>
          rw [I] at A
          simp only [List.getElem?_cons_zero,Option.some.injEq] at A
          rw [A] at ar eqn
          exact ⟨ar,eqn⟩
        | succ j =>
          rw [I,List.getElem?_cons_succ] at A
          obtain ⟨k',f',hk,hf,ok⟩ := fittedAt q.map width rs ks fs rest j _ A
          have Y : q.factors[i.val]?=some k' := by
            rw [← Array.getElem?_toList]
            rw [K,I,List.getElem?_cons_succ]; exact hk
          have Z : data[i.val]?=some f' := by
            rw [← Array.getElem?_toList]
            rw [F,I,List.getElem?_cons_succ]; exact hf
          simp only [fitted,Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨⟨hw,hp⟩,hm⟩ := ok
          refine ⟨hw,?_⟩
          rw [I] at Y Z
          rw [ite_eq_right (Nat.succ_ne_zero j),Y,Option.getD_some]
          exact ⟨hp,by simpa [resolvedTerms,Z,row,Fin.getElem_fin] using hm⟩

end MartonPFR.Certificate
