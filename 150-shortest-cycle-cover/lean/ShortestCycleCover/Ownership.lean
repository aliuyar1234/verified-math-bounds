import ShortestCycleCover.Forest

namespace ShortestCycleCover.Graph

theorem forest_contract_edge {G : Graph} {F : G.Mask} (forest : G.Forest F)
    {e : G.Edge} (he : F e=true) : (G.merge (G.tail e) (G.head e)).Forest (eraseBit F e) := by
  intro f sub even
  obtain ⟨g,eg,agree⟩ := G.merge_lift e f even
  have within : Submask g F := by
    intro i hi
    by_cases h : i=e
    · simpa [h] using he
    · rw [agree _ h] at hi
      have hh := sub i hi
      exact ((Bool.and_eq_true _ _).mp hh).1
  intro i
  have z := forest g within eg i
  by_cases h : i=e
  · subst i; have := sub e; simp [eraseBit] at this; exact this
  · simpa [agree _ h] using z

/-- Assign every edge of an arbitrary forest to one of its endpoints, with
    at most one edge assigned to any vertex. This includes disconnected forests. -/
theorem forest_owners (G : Graph) (F : G.Mask) (forest : G.Forest F) :
    ∃ owner : G.Edge → G.Vertex,
      (∀ i, F i=true → owner i=G.tail i ∨ owner i=G.head i) ∧
      ∀ i j, F i=true → F j=true → owner i=owner j → i=j := by
  classical
  by_cases some : ∃ e, F e=true
  · obtain ⟨e,he⟩ := some
    let u := G.tail e
    let w := G.head e
    let H := G.merge u w
    let R := eraseBit F e
    have ne : u≠w := forest_nonloop forest e he
    have smaller : G.size F=H.size R+1 := erase_count F e he
    obtain ⟨newOwner,newEnd,unique⟩ := forest_owners H R (forest_contract_edge forest he)
    let orig := fun i : G.Edge => if newOwner i=H.tail i then G.tail i else G.head i
    have endpoint (i : G.Edge) : orig i=G.tail i ∨ orig i=G.head i := by
      by_cases h : newOwner i=H.tail i <;> simp [orig,h]
    have lifted (i : G.Edge) (hi : R i=true) : mergeVertex u w (orig i)=newOwner i := by
      by_cases h : newOwner i=H.tail i
      · simp only [orig,h,↓reduceIte]; rfl
      · have j := (newEnd i hi).resolve_left h
        simp only [orig,h,↓reduceIte]; exact j.symm
    have uniq (i j : G.Edge) (hi : R i=true) (hj : R j=true)
        (eq : mergeVertex u w (orig i)=mergeVertex u w (orig j)) : i=j :=
      unique _ _ hi hj ((lifted i hi).symm.trans (eq.trans (lifted j hj)))
    have spare : ∃ v, (v=u ∨ v=w) ∧ ∀ i, R i=true → orig i≠v := by
      by_cases used : ∃ i, R i=true ∧ orig i=u
      · obtain ⟨i,hi,hu⟩ := used
        refine ⟨w,Or.inr rfl,?_⟩
        intro j hj hw
        have eq := uniq i j hi hj (by rw [hu,hw]; simp [mergeVertex,Ne.symm ne])
        exact ne (hu.symm.trans (eq ▸ hw))
      · exact ⟨u,Or.inl rfl,fun i hi eq => used ⟨i,hi,eq⟩⟩
    obtain ⟨v,hv,unused⟩ := spare
    let owner := fun i => if i=e then v else orig i
    have kept (i : G.Edge) (hi : F i=true) (ne : i≠e) : R i=true := by simp [R,eraseBit,hi,ne]
    refine ⟨owner,?_,?_⟩
    · intro i _
      by_cases h : i=e
      · subst i; simpa [owner,u,w] using hv
      · simpa [owner,h] using endpoint i
    · intro i j fi fj eq
      by_cases a : i=e
      · subst i; by_cases b : j=e
        · exact b.symm
        · have hh : v=orig j := by simpa [owner,b] using eq
          exact False.elim (unused j (kept _ fj b) hh.symm)
      · by_cases b : j=e
        · subst j
          have hh : orig i=v := by simpa [owner,a] using eq
          exact False.elim (unused i (kept _ fi a) hh)
        · apply uniq i j (kept _ fi a) (kept _ fj b)
          have hh : orig i=orig j := by simpa [owner,a,b] using eq
          rw [hh]
  · exact ⟨G.tail,fun _ _ => Or.inl rfl,fun i _ h _ _ => False.elim (some ⟨i,h⟩)⟩
termination_by G.size F
decreasing_by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) smaller.symm

end ShortestCycleCover.Graph
