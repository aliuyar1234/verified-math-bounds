import HypergraphTransversal.Defs

namespace HypergraphTransversal.Two

private theorem endpoints_length (M : List (α × α)) :
    (M.flatMap fun p => [p.1, p.2]).length = 2 * M.length := by
  induction M with
  | nil => simp
  | cons p M ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

/-- Select a common vertex for each matched pair and one vertex on every unmatched edge. -/
theorem matching_cover {H : Hypergraph n} (hu : Uniform H 5)
    (M : List (Fin H.edges.length × Fin H.edges.length))
    (hd : (M.flatMap fun p => [p.1,p.2]).Nodup)
    (hshared : ∀ p ∈ M, ∃ v, v ∈ H.edges[p.1] ∧ v ∈ H.edges[p.2]) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ T.length + M.length ≤ H.edges.length := by
  classical
  let ends := M.flatMap fun p => [p.1,p.2]
  let free := (List.finRange H.edges.length).filter (fun i => i ∉ ends)
  have hfree : free.Nodup := (List.nodup_finRange _).filter _
  have hdis : (free ++ ends).Nodup := List.nodup_append.mpr ⟨hfree,hd,by
    intro i hi j hj hij
    subst j
    have := (List.mem_filter.mp hi).2
    simp [hj] at this⟩
  have hn := hdis.length_le_of_subset (l₂ := List.finRange H.edges.length)
    (fun {_} _ => List.mem_finRange _)
  rw [List.length_append, List.length_finRange, show ends.length = 2*M.length from endpoints_length M] at hn
  let common (p : {p // p ∈ M}) := Classical.choose (hshared p.val p.property)
  have common_mem (p : {p // p ∈ M}) : common p ∈ H.edges[p.val.1] ∧ common p ∈ H.edges[p.val.2] :=
    Classical.choose_spec (hshared p.val p.property)
  have nonempty (i : Fin H.edges.length) : H.edges[i] ≠ [] := by
    intro h
    have hi := hu H.edges[i] (List.getElem_mem ..)
    simp [h] at hi
  let single (i : Fin H.edges.length) := H.edges[i].head (nonempty i)
  let W := M.attach.map common ++ free.map single
  let T := (List.finRange n).filter (fun x => x ∈ W)
  have ht : T.Nodup := (List.nodup_finRange _).filter _
  have memT (x : Fin n) : x ∈ T ↔ x ∈ W := by simp [T, List.mem_finRange]
  refine ⟨T,ht,?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    by_cases hi : i ∈ ends
    · obtain ⟨p,hp,hip⟩ := List.mem_flatMap.mp hi
      let q : {p // p ∈ M} := ⟨p,hp⟩
      refine ⟨common q,(memT _).mpr (List.mem_append_left _ (List.mem_map.mpr
        ⟨q,List.mem_attach M q,rfl⟩)),?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hip
      obtain h | h := hip
      · subst i
        exact (common_mem q).1
      · subst i
        exact (common_mem q).2
    · have hifree : i ∈ free := List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hi⟩
      exact ⟨single i,(memT _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨i,hifree,rfl⟩)),
        List.head_mem _⟩
  · have hsubset : T ⊆ W := fun {x} hx => (memT x).mp hx
    have hl := ht.length_le_of_subset hsubset
    simp only [W, List.length_append, List.length_map, List.length_attach] at hl
    omega

end HypergraphTransversal.Two
