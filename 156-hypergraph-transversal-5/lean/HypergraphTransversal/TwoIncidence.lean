import HypergraphTransversal.Counting

namespace HypergraphTransversal.Two

def inc (H : Hypergraph n) (v : Fin n) : List (Fin H.edges.length) :=
  (List.finRange _).filter fun i => v ∈ H.edges[i]

theorem mem_inc (H : Hypergraph n) (v : Fin n) (i : Fin H.edges.length) :
    i ∈ inc H v ↔ v ∈ H.edges[i] := by simp [inc, List.mem_finRange]

theorem inc_length (H : Hypergraph n) (v : Fin n) : (inc H v).length = degree H v := by
  have indexed : (List.finRange H.edges.length).map (fun i => H.edges[i]) = H.edges := by
    apply List.ext_getElem <;> simp
  unfold inc degree
  rw [← List.countP_eq_length_filter]
  exact (List.countP_map (p := fun e => decide (v ∈ e)) (f := fun i : Fin H.edges.length => H.edges[i])).symm.trans
    (congrArg (List.countP (fun e => decide (v ∈ e))) indexed)

def pair? : List α → Option (α × α)
  | [i,j] => some (i,j)
  | _ => none

theorem pair?_eq_some {l : List α} {e : α × α} : pair? l = some e ↔ l = [e.1,e.2] := by
  obtain ⟨i,j⟩ := e
  cases l with
  | nil => simp [pair?]
  | cons a t => cases t with
    | nil => simp [pair?]
    | cons b t => cases t <;> simp [pair?,Prod.mk.injEq]

theorem pair?_isSome (l : List α) : (pair? l).isSome = (l.length == 2) := by
  cases l with
  | nil => rfl
  | cons a t => cases t with
    | nil => rfl
    | cons b t => cases t <;> rfl

def shared (H : Hypergraph n) : List (Fin H.edges.length × Fin H.edges.length) :=
  (List.finRange n).filterMap fun v => pair? (inc H v)

theorem shared_length (H : Hypergraph n) :
    (shared H).length = (List.finRange n).countP (fun v => degree H v == 2) := by
  simp [shared, List.length_filterMap_eq_countP, pair?_isSome, inc_length]

theorem mem_shared (H : Hypergraph n) (e : Fin H.edges.length × Fin H.edges.length) :
    e ∈ shared H ↔ ∃ v, inc H v = [e.1,e.2] := by
  simp [shared, List.mem_finRange, pair?_eq_some]

theorem shared_of_inc_pair {H : Hypergraph n} (hd : MaxDegree H 2) {v : Fin n}
    {i j : Fin H.edges.length} (hne : i ≠ j) (hi : v ∈ H.edges[i]) (hj : v ∈ H.edges[j]) :
    (i,j) ∈ shared H ∨ (j,i) ∈ shared H := by
  have hm := (mem_inc H v i).mpr hi
  have hm' := (mem_inc H v j).mpr hj
  have hl : (inc H v).length ≤ 2 := (inc_length H v).symm ▸ hd v
  cases h : inc H v with
  | nil => simp [h] at hm
  | cons a t =>
    cases t with
    | nil => simp [h] at hm hm'; exact False.elim (hne (hm.trans hm'.symm))
    | cons b t =>
      cases t with
      | cons c t => simp [h] at hl
      | nil =>
        simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hm hm'
        rcases hm with hi | hi <;> rcases hm' with hj | hj
        · exact False.elim (hne (hi.trans hj.symm))
        · exact Or.inl ((mem_shared _ _).mpr ⟨v,by simpa [hi,hj] using h⟩)
        · exact Or.inr ((mem_shared _ _).mpr ⟨v,by simpa [hi,hj] using h⟩)
        · exact False.elim (hne (hi.trans hj.symm))

theorem shared_loopless (H : Hypergraph n) : ∀ e ∈ shared H, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨v,hv⟩ := (mem_shared H e).mp he
  have h : (inc H v).Nodup := (List.nodup_finRange _).filter _
  rw [hv] at h
  simpa using h

theorem shared_witness (H : Hypergraph n) :
    ∀ e ∈ shared H, ∃ v, v ∈ H.edges[e.1] ∧ v ∈ H.edges[e.2] := by
  intro e he
  obtain ⟨v,hv⟩ := (mem_shared H e).mp he
  exact ⟨v,(mem_inc H v _).mp (by simp [hv]),(mem_inc H v _).mp (by simp [hv])⟩

theorem shared_degree {H : Hypergraph n} (hu : Uniform H k) (i : Fin H.edges.length) :
    (shared H).countP (fun e => i == e.1 || i == e.2) ≤ k := by
  let edge := H.edges[i]
  have he : edge ∈ H.edges := List.getElem_mem _
  have bound : (List.finRange n).countP (fun v => decide (v ∈ edge)) = k := by
    rw [← mass_indicator]
    simp only [decide_eq_true_eq]
    exact (indicator_size (List.nodup_finRange n) (H.nodup _ he) (fun {_} _ => List.mem_finRange _)).trans (hu _ he)
  rw [← bound,shared,List.countP_filterMap]
  apply List.countP_mono_left
  intro v _ hv
  cases h : pair? (inc H v) with
  | none => simp [h] at hv
  | some e =>
    obtain ⟨a,b⟩ := e
    simp [h] at hv
    have hinc := pair?_eq_some.mp h
    apply decide_eq_true <| (mem_inc H v i).mp ?_
    rcases hv with hi | hi <;> simp [hinc,hi]

end HypergraphTransversal.Two
