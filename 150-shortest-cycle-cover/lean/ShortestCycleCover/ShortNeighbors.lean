import ShortestCycleCover.CyclicCuts
import ShortestCycleCover.CircuitWalk

namespace ShortestCycleCover.Graph

theorem Across.reverse {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b) : G.Across e b a := h.symm

theorem Across.ends {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b) (vs : List G.Vertex)
    (ha : a ∈ vs) (hb : b ∈ vs) : G.tail e ∈ vs ∧ G.head e ∈ vs := by
  rcases h with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp [ta,hd,ha,hb]

theorem Across.two_ends {G : Graph} {e : G.Edge} {a b x y : G.Vertex}
    (h : G.Across e a b) (k : G.Across e x y) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  unfold Across at h k; grind

theorem distinct_parallel {G : Graph} (c : G.Cubic) (cyclic : G.CyclicallyFourEdgeConnected)
    (large : 5≤G.n) {a b : G.Vertex} (ne : a≠b) {e f : G.Edge} (he : G.Across e a b)
    (hf : G.Across f a b) : e=f := by
  by_cases same : e=f
  · exact same
  · have size := short_edge_list c cyclic large [a,b] [e,f] (by simp [ne]) (by simp [same]) (Or.inl rfl) (by
      intro i hi; rcases (show i=e ∨ i=f by simpa using hi) with rfl|rfl
      · exact he.ends _ (by simp) (by simp)
      · exact hf.ends _ (by simp) (by simp))
    contradiction

theorem no_triangle {G : Graph} (c : G.Cubic) (cyclic : G.CyclicallyFourEdgeConnected)
    (large : 5≤G.n) {a b v : G.Vertex} (dn : [a,b,v].Nodup) {e f g : G.Edge}
    (he : G.Across e a b) (hf : G.Across f b v) (hg : G.Across g v a) : False := by
  have ne : a≠b ∧ a≠v ∧ b≠v := by simp [List.nodup_cons] at dn; exact ⟨dn.1.1,dn.1.2,dn.2⟩
  have unique : [e,f,g].Nodup := by
    simp [List.nodup_cons]
    have one : e≠f := fun h => by have := Across.two_ends (h ▸ he) hf; grind
    have two : e≠g := fun h => by have := Across.two_ends (h ▸ he) hg; grind
    have three : f≠g := fun h => by have := Across.two_ends (h ▸ hf) hg; grind
    exact ⟨⟨one,two⟩,three⟩
  have size := short_edge_list c cyclic large [a,b,v] [e,f,g] dn unique (Or.inr rfl) (by
    intro i hi; rcases (show i=e ∨ i=f ∨ i=g by simpa using hi) with rfl|rfl|rfl
    · exact he.ends _ (by simp) (by simp)
    · exact hf.ends _ (by simp) (by simp)
    · exact hg.ends _ (by simp) (by simp))
  contradiction

theorem perm_of_full_subset [DecidableEq α] (ls xs : List α) (nd : ls.Nodup) (nx : xs.Nodup)
    (subset : ls ⊆ xs) (equal : ls.length=xs.length) : ls.Perm xs := by
  apply (List.perm_ext_iff_of_nodup nd nx).mpr
  intro i; refine ⟨fun h => subset h,?_⟩; intro hi
  by_cases mem : i ∈ ls
  · exact mem
  · have h := (List.nodup_cons.mpr ⟨mem,nd⟩).length_le_of_subset (l₂:=xs) (by
      intro x hx; rcases List.mem_cons.mp hx with rfl|h
      · exact hi
      · exact subset h)
    simp only [List.length_cons,equal] at h; omega

theorem third_edge [DecidableEq α] (es : List α) (nd : es.Nodup) (size : es.length=3)
    {a b : α} (ha : a ∈ es) (hb : b ∈ es) (ne : a≠b) :
    ∃ e, es.Perm [e,a,b] ∧ e≠a ∧ e≠b := by
  have witness : ∃ e ∈ es, e≠a ∧ e≠b := by
    by_cases h : ∃ e ∈ es, e≠a ∧ e≠b
    · exact h
    · have sub : es ⊆ [a,b] := by
        intro e he; by_cases eq : e=a
        · simp [eq]
        · by_cases eq' : e=b
          · simp [eq']
          · exact False.elim (h ⟨e,he,eq,eq'⟩)
      have := nd.length_le_of_subset sub; simp [size] at this
  obtain ⟨e,he,ea,eb⟩ := witness
  have all : [e,a,b] ⊆ es := by intro i hi; rcases (show i=e ∨ i=a ∨ i=b by simpa using hi) with rfl|rfl|rfl <;> assumption
  exact ⟨e,(perm_of_full_subset [e,a,b] es (by simp [ea,eb,ne]) nd all (by simp [size])).symm,ea,eb⟩

end ShortestCycleCover.Graph
