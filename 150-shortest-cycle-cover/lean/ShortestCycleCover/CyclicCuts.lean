import ShortestCycleCover.CircuitExistence

namespace ShortestCycleCover.Graph

def inducedEdges (G : Graph) (S : G.Vertex → Bool) : G.Mask := fun e => S (G.tail e) && S (G.head e)

/-- A cut of size at most three cannot leave a circuit on each side.
    Forest means every even edge subset is empty, including for multigraphs. -/
def CyclicallyFourEdgeConnected (G : Graph) := ∀ S, G.size (G.cut S)≤3 →
  G.Forest (G.inducedEdges S) ∨ G.Forest (G.inducedEdges (fun v => !S v))

theorem complement_cut (G : Graph) (S : G.Vertex → Bool) : G.cut (fun v => !S v)=G.cut S := by
  funext e; change ((!S (G.tail e)) ^^ (!S (G.head e)))=(S (G.tail e) ^^ S (G.head e))
  cases S (G.tail e) <;> cases S (G.head e) <;> rfl

theorem vertex_partition (G : Graph) (S : G.Vertex → Bool) :
    (G.vertices.filter S).length+(G.vertices.filter (fun v => !S v)).length=G.n := by
  simp only [← nsum_bool,← nsum_add]
  have eq (v : G.Vertex) : (S v).toNat+(!S v).toNat=1 := by cases S v <;> rfl
  simp [eq,nsum_const,vertices]

theorem forest_side_small {G : Graph} (c : G.Cubic) (S : G.Vertex → Bool)
    (forest : G.Forest (G.inducedEdges S)) (cut : G.size (G.cut S)≤3) :
    (G.vertices.filter S).length ≤ 1 := by
  by_cases pos : ∃ v, S v=true
  · have bound := forest_size G _ forest S pos (fun _ h => (Bool.and_eq_true _ _).mp h)
    have h := cubic_cut c S
    have eq : G.internal (fun _ => true) S=G.size (G.inducedEdges S) := by unfold internal inducedEdges; simp
    rw [eq] at h; omega
  · have no : G.vertices.filter S=[] := List.filter_eq_nil_iff.mpr (by intro v _; cases h : S v <;> simp_all)
    rw [no]; exact Nat.zero_le _

theorem small_cut_sides {G : Graph} (c : G.Cubic) (cyclic : G.CyclicallyFourEdgeConnected)
    (S : G.Vertex → Bool) (cut : G.size (G.cut S)≤3) :
    (G.vertices.filter S).length ≤ 1 ∨ (G.vertices.filter (fun v => !S v)).length ≤ 1 := by
  rcases cyclic S cut with inside|outside
  · exact Or.inl (forest_side_small c _ inside cut)
  · exact Or.inr (forest_side_small c _ outside (G.complement_cut S ▸ cut))

theorem singleton_shore (G : Graph) (S : G.Vertex → Bool) (length : (G.vertices.filter S).length≤1)
    (positive : 0<G.size (G.cut S)) : ∃ v, G.cut S=G.endParity v := by
  cases h : G.vertices.filter S with
  | nil =>
    have off (v : G.Vertex) : S v=false := by simpa using List.filter_eq_nil_iff.mp h v (List.mem_finRange _)
    obtain ⟨e,he⟩ := (G.size_positive_iff _).mp positive; simp [cut,off] at he
  | cons v vs =>
    have tail : vs=[] := by rw [h] at length; cases vs <;> simp_all
    rw [tail] at h
    have eq (w : G.Vertex) : S w=decide (w=v) := by
      apply Bool.eq_iff_iff.mpr
      have hh : w ∈ G.vertices.filter S ↔ w=v := by simp [h]
      simpa using hh
    exact ⟨v,congrArg G.cut (funext eq)⟩

theorem cyclic_trivial_three {G : Graph} (c : G.Cubic) (cyclic : G.CyclicallyFourEdgeConnected) :
    G.TrivialThreeCuts := by
  intro S three
  rcases small_cut_sides c cyclic S (by omega) with a|b
  · exact G.singleton_shore S a (by omega)
  · have eq := G.complement_cut S
    obtain ⟨v,hv⟩ := G.singleton_shore (fun v => !S v) b (by rw [eq]; omega)
    exact ⟨v,eq.symm.trans hv⟩

/-- Two vertices span at most one edge and three vertices at most two,
    whenever the graph contains at least five vertices. -/
theorem short_edge_list {G : Graph} (c : G.Cubic) (cyclic : G.CyclicallyFourEdgeConnected)
    (large : 5≤G.n) (vs : List G.Vertex) (es : List G.Edge) (vn : vs.Nodup) (en : es.Nodup)
    (short : vs.length=2 ∨ vs.length=3)
    (internalEdges : ∀ e ∈ es, G.tail e ∈ vs ∧ G.head e ∈ vs) : es.length<vs.length := by
  let S := fun v => decide (v ∈ vs)
  have region : (G.vertices.filter S).length=vs.length := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)) vn).mpr
    intro v; simp [S]
  have extra : es.length≤G.internal (fun _ => true) S := by
    apply en.length_le_of_subset; intro e he
    have ends := internalEdges e he
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [S,ends]⟩
  have sides := G.vertex_partition S
  have cut := cubic_cut c S
  by_cases tooMany : vs.length ≤ es.length
  · have small : G.size (G.cut S)≤3 := by omega
    rcases small_cut_sides c cyclic S small with hp|hp <;> omega
  · omega

end ShortestCycleCover.Graph
