import ShortestCycleCover.FlowLift

namespace ShortestCycleCover.Graph

theorem representative_idem (G : Graph) (T : G.Mask) (v : G.Vertex) :
    G.representative T (G.representative T v)=G.representative T v := by
  have eq := Quotient.sound (s:=G.fiberSetoid T) (G.representative_closed T v)
  exact congrArg (fun q : Quotient (G.fiberSetoid T) => Classical.choose (Quotient.exists_rep q)) eq

/-- Choose one vertex in every contraction class, preferring an unselected
    vertex. The nonrepresentatives count the decrease in vertex count. -/
noncomputable def rankRoot (G : Graph) (T : G.Mask) (selected : G.Vertex → Bool) (v : G.Vertex) : G.Vertex := by
  classical
  exact if h : ∃ w, G.representative T w=G.representative T v ∧ selected w=false then Classical.choose h
    else G.representative T v

theorem rankRoot_class (G : Graph) (T : G.Mask) (sel : G.Vertex → Bool) (v : G.Vertex) :
    G.representative T (G.rankRoot T sel v)=G.representative T v := by
  unfold rankRoot
  split
  next h => exact (Classical.choose_spec h).1
  next => exact G.representative_idem T v

theorem rankRoot_same (G : Graph) (T : G.Mask) (sel : G.Vertex → Bool) (u v : G.Vertex)
    (h : G.representative T u=G.representative T v) : G.rankRoot T sel u=G.rankRoot T sel v := by
  unfold rankRoot; simp only [h]

theorem rankRoot_prefers (G : Graph) (T : G.Mask) (sel : G.Vertex → Bool) (u v : G.Vertex)
    (same : G.representative T u=G.representative T v) (off : sel v=false) :
    sel (G.rankRoot T sel u)=false := by
  have h : ∃ w, G.representative T w=G.representative T u ∧ sel w=false := ⟨v,same.symm,off⟩
  unfold rankRoot; rw [dite_eq_left h]; exact (Classical.choose_spec h).2

def rankByRoots (G : Graph) (root : G.Vertex → G.Vertex) :=
  (G.vertices.filter (fun v => decide (root v≠v))).length

theorem rank_difference (G : Graph) (root : G.Vertex → G.Vertex) :
    G.rankByRoots root+(G.vertices.filter (fun v => decide (root v=v))).length=G.n := by
  unfold rankByRoots
  simp only [← nsum_bool,← nsum_add]
  have count (v : G.Vertex) : (decide (root v≠v)).toNat+(decide (root v=v)).toNat=1 := by
    by_cases h : root v=v <;> simp [h]
  simp only [count,nsum_const,vertices,List.length_finRange,Nat.one_mul]

theorem marked_rank (G : Graph) (T : G.Mask) (selected : G.Vertex → Bool)
    (proper : ∀ e, T e=true → G.tail e≠G.head e)
    (marked : ∀ e, T e=true → selected (G.tail e)=true ∨ selected (G.head e)=true)
    (degree : ∀ v, selected v=true → G.degree T v ≤ 5) :
    G.size T ≤ 5*G.rankByRoots (G.rankRoot T selected) := by
  classical
  let root := G.rankRoot T selected
  have assign (e : G.Edge) (he : T e=true) : ∃ v,
      (v=G.tail e ∨ v=G.head e) ∧ selected v=true ∧ root v≠v := by
    have same := G.representative_edge T e he
    have roots := G.rankRoot_same T selected _ _ same
    have distinct := proper e he
    have pick (u v : G.Vertex) (duv : u≠v) (hu : selected u=true)
        (eq : G.representative T u=G.representative T v) (sroot : root u=root v) :
        (selected u=true ∧ root u≠u) ∨ (selected v=true ∧ root v≠v) := by
      by_cases self : root u=u
      · right
        have vsel : selected v=true := by
          cases hv : selected v with
          | true => rfl
          | false =>
            have bad := G.rankRoot_prefers T selected u v eq hv
            change selected (root u)=false at bad
            rw [self,hu] at bad; contradiction
        exact ⟨vsel,fun hv => duv (self.symm.trans (sroot.trans hv))⟩
      · exact Or.inl ⟨hu,self⟩
    have either : (selected (G.tail e)=true ∧ root (G.tail e)≠G.tail e) ∨
        (selected (G.head e)=true ∧ root (G.head e)≠G.head e) := by
      rcases marked e he with hu|hv
      · exact pick _ _ distinct hu same roots
      · exact (pick _ _ (Ne.symm distinct) hv same.symm roots.symm).symm
    rcases either with h|h
    · exact ⟨G.tail e,Or.inl rfl,h⟩
    · exact ⟨G.head e,Or.inr rfl,h⟩
  let owner := fun e => if h : T e=true then Classical.choose (assign e h) else G.tail e
  have spec (e : G.Edge) (he : T e=true) :
      (owner e=G.tail e ∨ owner e=G.head e) ∧ selected (owner e)=true ∧ root (owner e)≠owner e := by
    simp only [owner,dite_eq_left he]; exact Classical.choose_spec (assign e he)
  let load := fun v : G.Vertex => nsum G.edges (fun e => if owner e=v then (T e).toNat else 0)
  have size : nsum G.vertices load=G.size T := by
    unfold load; rw [nsum_swap]
    have each (e : G.Edge) : nsum G.vertices (fun v => if owner e=v then (T e).toNat else 0)=(T e).toNat := by
      rw [nsum_pick G.vertices (List.nodup_finRange _) (owner e) (fun _ => (T e).toNat),ite_eq_left (List.mem_finRange _)]
    simp only [each,nsum_bool]; rfl
  have le (v : G.Vertex) : load v ≤ 5*(decide (root v≠v)).toNat := by
    by_cases eligible : selected v=true ∧ root v≠v
    · have h : load v ≤ G.degree T v := by
        apply nsum_mono; intro e _
        cases he : T e with
        | false => simp
        | true =>
          have endp := (spec e he).1
          by_cases eq : owner e=v <;> rcases endp with h|h <;> simp_all
      have := degree v eligible.1; simp [eligible.2]; omega
    · have h : load v=0 := by
        apply nsum_zero; intro e _
        by_cases eq : owner e=v
        · cases he : T e with
          | false => simp
          | true => exact False.elim (eligible (eq ▸ (spec e he).2))
        · simp [eq]
      rw [h]; omega
  have bound := nsum_mono (xs:=G.vertices) (fun v _ => le v)
  rw [size,nsum_scale,nsum_bool] at bound
  exact bound

end ShortestCycleCover.Graph
