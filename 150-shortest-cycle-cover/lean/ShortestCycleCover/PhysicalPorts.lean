import ShortestCycleCover.IncidenceSums

namespace ShortestCycleCover.Graph
open Cubic

noncomputable def RingFamily.neighbors {G : Graph} (f : RingFamily G) (p : Fin f.n) : List G.Vertex :=
  ((List.finRange 5).map (f.ports p).far).filter (fun v => (f.owner v).isNone)

noncomputable def RingFamily.ownerId {G : Graph} (f : RingFamily G) (base : Fin f.n) (v : G.Vertex) :=
  ((f.owner v).map Prod.fst).getD base

noncomputable def RingFamily.links {G : Graph} (f : RingFamily G) (base : Fin f.n) :=
  (G.edges.filter f.link).map (fun e => (e,(f.ownerId base (G.tail e),f.ownerId base (G.head e))))

noncomputable def RingFamily.outsideEdges {G : Graph} (f : RingFamily G) :=
  (G.edges.filter f.outer).map (fun e => (e,(G.tail e,G.head e)))

theorem RingFamily.link_edges {G : Graph} (f : RingFamily G) (base : Fin f.n) :
    (f.links base).map Prod.fst=G.edges.filter f.link := by simp [links,List.map_map,Function.comp_def]

theorem RingFamily.out_edges {G : Graph} (f : RingFamily G) :
    f.outsideEdges.map Prod.fst=G.edges.filter f.outer := by simp [outsideEdges,List.map_map,Function.comp_def]

theorem RingFamily.link_kind {G : Graph} (f : RingFamily G) (e : G.Edge) :
    f.link e=true ↔ f.shape e=.link := by
  cases a : f.owner (G.tail e) <;> cases b : f.owner (G.head e) <;> simp [link,joins,shape,kind,a,b]

theorem RingFamily.out_kind {G : Graph} (f : RingFamily G) (e : G.Edge) :
    f.outer e=true ↔ f.shape e=.exterior := by
  cases a : f.owner (G.tail e) <;> cases b : f.owner (G.head e) <;> simp [outer,exteriorEnds,shape,kind,a,b]
  split <;> simp

theorem RingFamily.spoke_ends {G : Graph} (f : RingFamily G) (c : G.Cubic) {e : G.Edge} {p : Fin f.n} {i : Fin 5}
    {v : G.Vertex} (h : f.shape e=.spoke p i v) : G.Across e ((f.ring p).node i) v ∧ f.owner v=none := by
  cases a : f.owner (G.tail e) with
  | none =>
    cases b : f.owner (G.head e) with
    | none => simp [shape,kind,a,b] at h
    | some t =>
      obtain ⟨q,j⟩ := t
      simp only [shape,kind,a,b,PortEdge.spoke.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨Or.inr ⟨rfl,((f.owner_spec c _ _ _).mp b).symm⟩,a⟩
  | some t =>
    cases b : f.owner (G.head e) with
    | none =>
      obtain ⟨q,j⟩ := t
      simp only [shape,kind,a,b,PortEdge.spoke.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨Or.inl ⟨((f.owner_spec c _ _ _).mp a).symm,rfl⟩,b⟩
    | some s => simp only [shape,kind,a,b] at h; split at h <;> contradiction

theorem RingFamily.spoke_identifies {G : Graph} (f : RingFamily G) (c : G.Cubic) {e : G.Edge} {p : Fin f.n} {i : Fin 5}
    {v : G.Vertex} (h : f.shape e=.spoke p i v) : e=(f.ports p).port i ∧ (f.ports p).far i=v := by
  obtain ⟨sp,off⟩ := f.spoke_ends c h
  have ne : (f.ring p).node i≠v := by intro eq; have same := f.owner_node c p i; rw [eq,off] at same; contradiction
  have mem := ((f.ports p).star i).mem_iff.mp (List.mem_filter.mpr ⟨List.mem_finRange _,sp.crosses_star ne⟩)
  have no (j : Fin 5) : e≠(f.ring p).edge j := by intro eq; rw [eq,f.rim_shape c] at h; contradiction
  have eq : e=(f.ports p).port i := by
    rcases (show e=(f.ports p).port i ∨ e=(f.ring p).edge i ∨ e=(f.ring p).edge (prev i) by simpa using mem) with h|h|h
    · exact h
    · exact False.elim (no _ h)
    · exact False.elim (no _ h)
  rw [eq] at sp
  have ends := ((f.ports p).spans i).two_ends sp
  exact ⟨eq,by grind⟩

theorem RingFamily.neighbor_of_shape {G : Graph} (f : RingFamily G) (c : G.Cubic) {e : G.Edge} {p : Fin f.n} {i : Fin 5}
    {v : G.Vertex} (h : f.shape e=.spoke p i v) : v ∈ f.neighbors p := by
  obtain ⟨_,far⟩ := f.spoke_identifies c h
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,far⟩,by simp [(f.spoke_ends c h).2]⟩

theorem RingFamily.unique_neighbor_of_shape {G : Graph} (f : RingFamily G) (c : G.Cubic) {e g : G.Edge}
    {p : Fin f.n} {i j : Fin 5} {v : G.Vertex} (h : f.shape e=.spoke p i v) (k : f.shape g=.spoke p j v) : e=g := by
  obtain ⟨a,b⟩ := f.spoke_identifies c h
  obtain ⟨s,t⟩ := f.spoke_identifies c k
  rw [a,s,f.uniqueFar p _ _ (b.trans t.symm)]

theorem RingFamily.port_types {G : Graph} (f : RingFamily G) (c : G.Cubic) (base p : Fin f.n) (i : Fin 5) :
    (∃ o, f.shape ((f.ports p).port i)=.spoke p i o) ∨ (f.shape ((f.ports p).port i)=.link ∧
      ∃ uv ∈ (f.links base).map Prod.snd, p=uv.1 ∨ p=uv.2) := by
  let e := (f.ports p).port i
  cases h : f.owner ((f.ports p).far i) with
  | none => exact Or.inl ⟨(f.ports p).far i,by simp [f.port_shape c,h]⟩
  | some pair =>
    have link : f.shape e=.link := by simp [e,f.port_shape c,h]
    have on := (f.link_kind e).mpr link
    let ends := (f.ownerId base (G.tail e),f.ownerId base (G.head e))
    have mem : ends ∈ (f.links base).map Prod.snd :=
      List.mem_map.mpr ⟨(e,ends),List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,on⟩,rfl⟩,rfl⟩
    refine Or.inr ⟨link,ends,mem,?_⟩
    have eSp := (f.ports p).spans i
    change G.Across e _ _ at eSp
    rcases eSp with ⟨ta,_⟩|⟨_,hd⟩
    · left; simp [ends,ta,ownerId,f.owner_node c]
    · right; simp [ends,hd,ownerId,f.owner_node c]

theorem RingFamily.vertex_types {G : Graph} (f : RingFamily G) (c : G.Cubic) (br : G.Bridgeless) (v : G.Vertex) :
    (∃ p i, (G.edges.filter (G.endParity v)).Perm [(f.ports p).port i,(f.ring p).edge i,(f.ring p).edge (prev i)]) ∨
    (∃ a b d, (G.edges.filter (G.endParity v)).Perm [a,b,d] ∧
      (∀ e ∈ [a,b,d], f.shape e=.exterior ∨ ∃ p i, f.shape e=.spoke p i v) ∧
      (∀ e ∈ [a,b,d], f.shape e=.exterior → ∃ uv ∈ f.outsideEdges.map Prod.snd, v=uv.1 ∨ v=uv.2)) := by
  cases atv : f.owner v with
  | some t => obtain ⟨p,i⟩ := t; exact Or.inl ⟨p,i,(f.owner_spec c _ _ _ |>.mp atv) ▸ (f.ports p).star i⟩
  | none =>
    let star := G.edges.filter (G.endParity v)
    have size : star.length=3 := by
      have h := crossing_star c br (fun _ => true) v; rw [nsum_const] at h
      change _=1*star.length at h; have hc := c v; omega
    have triple : ∃ a b d, star=[a,b,d] := by
      match star with
      | [a,b,d] => exact ⟨a,b,d,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at size
    obtain ⟨a,b,d,list⟩ := triple
    have endpoint (e : G.Edge) (he : e ∈ [a,b,d]) : G.tail e=v ∨ G.head e=v := by
      rw [← list] at he; have cut := (List.mem_filter.mp he).2
      change (decide (G.tail e=v) ^^ decide (G.head e=v))=true at cut
      by_cases t : G.tail e=v <;> by_cases k : G.head e=v <;> simp_all
    refine Or.inr ⟨a,b,d,list ▸ List.Perm.refl _,?_,?_⟩
    · intro e he
      rcases endpoint e he with ta|hd
      · cases k : f.owner (G.head e) with
        | none => exact Or.inl (by simp [shape,kind,ta,atv,k])
        | some s => exact Or.inr ⟨s.1,s.2,by simp [shape,kind,ta,atv,k]⟩
      · cases k : f.owner (G.tail e) with
        | none => exact Or.inl (by simp [shape,kind,hd,atv,k])
        | some s => exact Or.inr ⟨s.1,s.2,by simp [shape,kind,hd,atv,k]⟩
    · intro e he ext
      let uv := (G.tail e,G.head e)
      refine ⟨uv,List.mem_map.mpr ⟨(e,uv),List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,(f.out_kind e).mpr ext⟩,rfl⟩,rfl⟩,?_⟩
      rcases endpoint e he with h|h <;> simp [uv,h]

end ShortestCycleCover.Graph
