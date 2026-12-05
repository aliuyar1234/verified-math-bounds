import ShortestCycleCover.FiveCycle
import ShortestCycleCover.RingSpokes

namespace ShortestCycleCover.Graph
open Cubic

theorem Across.cut_eq {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b) (S : G.Vertex → Bool) :
    G.cut S e=(S a ^^ S b) := by
  rcases h with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp [cut,ta,hd,Bool.xor_comm]

theorem RimPorts.unique_port {G : Graph} {C : G.Mask} {r : PentagonRing G C} (s : RimPorts r)
    (out : ∀ i, G.verticesOf C (s.far i)=false) (i j : Fin 5) (eq : s.port i=s.port j) : i=j := by
  have a := s.spans i; rw [eq] at a
  rcases a.two_ends (s.spans j) with same|rev
  · exact r.uniqueNode _ _ same.1
  · have node := (r.nodes _).mpr ⟨i,rfl⟩; rw [rev.1,out] at node; contradiction

theorem RimPorts.unique_far {G : Graph} {C : G.Mask} {r : PentagonRing G C} (s : RimPorts r)
    (isolated : G.IsolatedPentagon C) (c : G.Cubic) (br : G.Bridgeless)
    (cyclic : G.CyclicallyFourEdgeConnected) (large : 5≤G.n) (i j : Fin 5) (eq : s.far i=s.far j) : i=j := by
  by_cases same : i=j
  · exact same
  let v := s.far i
  have outside := s.outside c br cyclic large i
  have ne (k : Fin 5) : r.node k≠v := by
    intro h; have active := (r.nodes _).mpr ⟨k,rfl⟩; rw [h] at active; change G.verticesOf C v=false at outside; simp_all
  have one := s.spans i
  have two := s.spans j; rw [← eq] at two
  by_cases adjacent : Adjacent5 i j
  · obtain ⟨_,_,a⟩ := r.adj_edge adjacent
    have nd : [r.node i,r.node j,v].Nodup := by simp [r.node_ne same,ne]
    exact False.elim (no_triangle c cyclic large nd a two one.reverse)
  · obtain ⟨a,b,distinct,ia,ab,bj⟩ := pentagon_steps.2.2 i j same adjacent
    obtain ⟨e,he,se⟩ := r.adj_edge ia
    obtain ⟨f,_,sf⟩ := r.adj_edge ab
    obtain ⟨g,_,sg⟩ := r.adj_edge bj
    have mapped : [r.node i,r.node a,r.node b,r.node j].Nodup := distinct.map r.node (fun _ _ ne eq => ne (r.uniqueNode _ _ eq))
    have nd : [r.node i,r.node a,r.node b,r.node j,v].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,and_true] at mapped ⊢
      grind
    let mask := edgeListMask [e,f,g,s.port j,s.port i]
    have pent : G.Pentagon mask := five_cycle nd se sf sg two one.reverse
    have portOn : mask (s.port i)=true := by simp [mask,edgeListMask]
    have other : C≠mask := fun id => Bool.noConfusion ((s.external i).symm.trans ((congrFun id (s.port i)).trans portOn))
    have off := isolated.2 mask pent other e he
    have on : mask e=true := by simp [mask,edgeListMask]
    simp_all

theorem RimPorts.five_spokes {G : Graph} {C : G.Mask} {r : PentagonRing G C} (s : RimPorts r)
    (pent : G.Pentagon C) (out : ∀ i, G.verticesOf C (s.far i)=false) :
    ∃ geom : FiveSpokes G C, geom.port=s.port ∧ geom.side=G.verticesOf C := by
  let S := G.verticesOf C
  have node (i : Fin 5) : S (r.node i)=true := (r.nodes _).mpr ⟨i,rfl⟩
  have crossing (i : Fin 5) : G.cut S (s.port i)=true := by rw [(s.spans i).cut_eq S,node]; exact (by simp [S,out])
  have border : (G.edges.filter (G.cut S)).Perm ((List.finRange 5).map s.port) := by
    have uniq : ((List.finRange 5).map s.port).Nodup :=
      (List.nodup_finRange _).map s.port (fun _ _ ne eq => ne (s.unique_port out _ _ eq))
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)) uniq).mpr
    intro e
    simp only [List.mem_filter,List.mem_finRange,true_and,List.mem_map]
    constructor
    · intro cut
      have some : S (G.tail e)=true ∨ S (G.head e)=true := by
        change (S (G.tail e) ^^ S (G.head e))=true at cut
        cases a : S (G.tail e) <;> cases b : S (G.head e) <;> simp_all
      have nloop : G.tail e≠G.head e := by intro loop; simp [Graph.cut,loop] at cut
      have portFor (v : G.Vertex) (here : S v=true) (endpt : G.tail e=v ∨ G.head e=v) : ∃ i, s.port i=e := by
        obtain ⟨i,hi⟩ := (r.nodes v).mp here
        have atNode : G.endParity (r.node i) e=true := by
          rw [hi]; rcases endpt with l|h
          · have other : G.head e≠v := by grind
            simp [endParity,Graph.cut,l,other]
          · have other : G.tail e≠v := by grind
            simp [endParity,Graph.cut,h,other]
        have mem := (s.star i).mem_iff.mp (List.mem_filter.mpr ⟨List.mem_finRange _,atNode⟩)
        have no (j : Fin 5) : e≠r.edge j := by
          intro same
          have internal := G.internal_edges C _ ((r.edges e).mpr ⟨j,same.symm⟩)
          simp [Graph.cut,S,internal] at cut
        rcases (show e=s.port i ∨ e=r.edge i ∨ e=r.edge (prev i) by simpa using mem) with p|l|h
        · exact ⟨i,p.symm⟩
        · exact False.elim (no _ l)
        · exact False.elim (no _ h)
      rcases some with l|h
      · exact portFor _ l (Or.inl rfl)
      · exact portFor _ h (Or.inr rfl)
    · rintro ⟨i,rfl⟩; exact crossing i
  refine ⟨⟨S,s.port,?_,border,?_⟩,rfl,rfl⟩
  · have order := (G.circuit_order C pent.1).trans pent.2; change (G.vertices.filter (G.verticesOf C)).length%2=1; omega
  · intro i
    refine ⟨r.node i,r.edge i,r.edge (prev i),(r.edges _).mpr ⟨_,rfl⟩,(r.edges _).mpr ⟨_,rfl⟩,?_⟩
    exact (s.star i).trans ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ [])))

end ShortestCycleCover.Graph
