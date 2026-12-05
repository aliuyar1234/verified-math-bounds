import ShortestCycleCover.ShortNeighbors
import ShortestCycleCover.PentagonRing

namespace ShortestCycleCover.Graph
open Cubic

def Adjacent5 (i j : Fin 5) := next5 i=j ∨ next5 j=i
instance (i j : Fin 5) : Decidable (Adjacent5 i j) := inferInstanceAs (Decidable (_ ∨ _))

set_option maxSynthPendingDepth 128 in
set_option maxRecDepth 8192 in
theorem pentagon_steps : (∀ i : Fin 5, next5 (prev i)=i ∧ prev (next5 i)=i ∧ i≠prev i ∧ i≠next5 i) ∧
    (∀ i j : Fin 5, i≠j → ¬Adjacent5 i j → ∃ k : Fin 5, k≠i ∧ k≠j ∧ Adjacent5 i k ∧ Adjacent5 k j) ∧
    (∀ i j : Fin 5, i≠j → ¬Adjacent5 i j → ∃ a b : Fin 5, [i,a,b,j].Nodup ∧ Adjacent5 i a ∧ Adjacent5 a b ∧ Adjacent5 b j) := by
  unfold Adjacent5
  exact ⟨by decide,by decide,by decide⟩

theorem Across.crosses_star {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b) (ne : a≠b) :
    G.endParity a e=true := by rcases h with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp [endParity,cut,ta,hd,Ne.symm ne]

theorem PentagonRing.node_ne {G : Graph} {C : G.Mask} (r : PentagonRing G C) {i j : Fin 5} (ne : i≠j) : r.node i≠r.node j :=
  fun eq => ne (r.uniqueNode i j eq)

theorem PentagonRing.adj_edge {G : Graph} {C : G.Mask} (r : PentagonRing G C) {i j : Fin 5} (adj : Adjacent5 i j) :
    ∃ e, C e=true ∧ G.Across e (r.node i) (r.node j) := by
  rcases adj with h|h
  · exact ⟨r.edge i,(r.edges _).mpr ⟨i,rfl⟩,h ▸ r.spans i⟩
  · exact ⟨r.edge j,(r.edges _).mpr ⟨j,rfl⟩,h ▸ (r.spans j).reverse⟩

structure RimPorts {G : Graph} {C : G.Mask} (r : PentagonRing G C) where
  port : Fin 5 → G.Edge
  far : Fin 5 → G.Vertex
  spans : ∀ i, G.Across (port i) (r.node i) (far i)
  external : ∀ i, C (port i)=false
  star : ∀ i, (G.edges.filter (G.endParity (r.node i))).Perm [port i,r.edge i,r.edge (prev i)]

theorem PentagonRing.rim_ports {G : Graph} {C : G.Mask} (r : PentagonRing G C) (c : G.Cubic) (br : G.Bridgeless) :
    Nonempty (RimPorts r) := by
  have one (i : Fin 5) :
      ∃ (e : G.Edge) (v : G.Vertex), G.Across e (r.node i) v ∧ C e=false ∧
      (G.edges.filter (G.endParity (r.node i))).Perm [e,r.edge i,r.edge (prev i)] := by
    let a := r.node i
    let star := G.edges.filter (G.endParity a)
    have size : star.length=3 := by
      have h := crossing_star c br (fun _ => true) a
      rw [nsum_const] at h; change _=1*star.length at h; have hc := c a; omega
    have right := r.spans i; have left := (r.spans (prev i)).reverse
    rw [(pentagon_steps.1 i).1] at left
    have hit (e : G.Edge) (h : G.endParity a e=true) : e ∈ star := List.mem_filter.mpr ⟨List.mem_finRange _,h⟩
    have rightStar := hit _ (right.crosses_star (r.node_ne (pentagon_steps.1 i).2.2.2))
    have leftStar := hit _ (left.crosses_star (r.node_ne (pentagon_steps.1 i).2.2.1))
    have ne : r.edge i≠r.edge (prev i) := fun eq => (pentagon_steps.1 i).2.2.1 (r.uniqueEdge _ _ eq)
    obtain ⟨e,per,first,second⟩ := third_edge star (List.filter_sublist.nodup (List.nodup_finRange _)) size rightStar leftStar ne
    have mem : e ∈ star := per.mem_iff.mpr (by simp)
    have cut := (List.mem_filter.mp mem).2
    have incident : G.tail e=a ∨ G.head e=a := by
      change (decide (G.tail e=a) ^^ decide (G.head e=a))=true at cut
      by_cases h : G.tail e=a <;> by_cases k : G.head e=a <;> simp_all
    have across : G.Across e a (G.otherEnd a e) := by
      by_cases eq : G.tail e=a
      · exact Or.inl ⟨eq,by simp [otherEnd,eq]⟩
      · exact Or.inr ⟨by simp [otherEnd,eq],incident.resolve_left eq⟩
    have notC : C e=false := by
      cases h : C e with
      | false => rfl
      | true =>
        obtain ⟨j,hj⟩ := (r.edges e).mp h
        have jspan := r.spans j; rw [hj] at jspan
        rcases across.two_ends jspan with same|rev
        · exact False.elim (first (hj ▸ congrArg r.edge (r.uniqueNode _ _ same.1).symm))
        · have ei : i=next5 j := r.uniqueNode _ _ rev.1
          have jprev : prev i=j := by rw [ei,(pentagon_steps.1 j).2.1]
          exact False.elim (second (hj.symm.trans (congrArg r.edge jprev.symm)))
    exact ⟨e,_,across,notC,per⟩
  let e := fun i => Classical.choose (one i)
  let v := fun i => Classical.choose (Classical.choose_spec (one i))
  have ok := fun i => Classical.choose_spec (Classical.choose_spec (one i))
  exact ⟨⟨e,v,fun i => (ok i).1,fun i => (ok i).2.1,fun i => (ok i).2.2⟩⟩

theorem RimPorts.outside {G : Graph} {C : G.Mask} {r : PentagonRing G C} (s : RimPorts r)
    (c : G.Cubic) (br : G.Bridgeless) (cyclic : G.CyclicallyFourEdgeConnected) (large : 5≤G.n)
    (i : Fin 5) : G.verticesOf C (s.far i)=false := by
  cases h : G.verticesOf C (s.far i) with
  | false => rfl
  | true =>
    obtain ⟨j,eq⟩ := (r.nodes _).mp h
    have span := s.spans i; rw [← eq] at span
    have ne : i≠j := by
      rintro rfl; have loopless := cubic_loopless c br (s.port i); rcases span with v|v <;> grind
    by_cases adj : Adjacent5 i j
    · obtain ⟨e,on,between⟩ := r.adj_edge adj
      have same := distinct_parallel c cyclic large (r.node_ne ne) span between
      have off := s.external i; rw [same,on] at off; contradiction
    · obtain ⟨k,ki,kj,ik,jk⟩ := pentagon_steps.2.1 i j ne adj
      obtain ⟨e,_,a⟩ := r.adj_edge ik; obtain ⟨f,_,b⟩ := r.adj_edge jk
      have nodes : [r.node i,r.node k,r.node j].Nodup := by simp [r.node_ne (Ne.symm ki),r.node_ne ne,r.node_ne kj]
      exact False.elim (no_triangle c cyclic large nodes a b span.reverse)

end ShortestCycleCover.Graph
