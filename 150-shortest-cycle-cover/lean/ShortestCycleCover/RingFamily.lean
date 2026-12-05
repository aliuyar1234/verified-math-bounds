import ShortestCycleCover.IsolatedRing
import ShortestCycleCover.PentagonCoordinates

namespace ShortestCycleCover.Graph
open Cubic

structure RingFamily (G : Graph) where
  n : Nat
  mask : Fin n → G.Mask
  masks : ((List.finRange n).map mask).Nodup
  family : ∀ F, F ∈ (List.finRange n).map mask ↔ G.IsolatedPentagon F
  ring : ∀ p, PentagonRing G (mask p)
  ports : ∀ p, RimPorts (ring p)
  outside : ∀ p i, G.verticesOf (mask p) ((ports p).far i)=false
  uniqueFar : ∀ p i j, (ports p).far i=(ports p).far j → i=j

theorem ordered_pentagons {G : Graph} (c : G.Cubic) (br : G.Bridgeless) (cyclic : G.CyclicallyFourEdgeConnected) :
    Nonempty (RingFamily G) := by
  obtain ⟨ps,nd,all⟩ := G.isolated_family
  let mask := fun i : Fin ps.length => ps[i.val]
  have listed : (List.finRange ps.length).map mask=ps := by unfold List.finRange; rw [List.map_ofFn]; exact List.ofFn_getElem
  have iso (i : Fin ps.length) : G.IsolatedPentagon (mask i) := (all _).mp (List.getElem_mem ..)
  let ring := fun i => Classical.choice (pentagon_ring _ (iso i).1)
  let ports := fun i => Classical.choice ((ring i).rim_ports c br)
  have size (i : Fin ps.length) : 5≤G.n := by
    have order := (G.circuit_order _ (iso i).1.1).trans (iso i).1.2
    have b := List.length_filter_le (G.verticesOf (mask i)) G.vertices
    simpa [order,vertices] using b
  exact ⟨⟨ps.length,mask,(congrArg List.Nodup listed).mpr nd,fun F => (congrArg (fun ls => F ∈ ls) listed).to_iff.trans (all F),ring,ports,
    fun p => (ports p).outside c br cyclic (size p),
    fun p => (ports p).unique_far (iso p) c br cyclic (size p)⟩⟩

theorem RingFamily.iso {G : Graph} (f : RingFamily G) (p : Fin f.n) : G.IsolatedPentagon (f.mask p) :=
  (f.family _).mp (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩)

theorem RingFamily.mask_inj {G : Graph} (f : RingFamily G) {p q : Fin f.n} (eq : f.mask p=f.mask q) : p=q := by
  have h := List.pairwise_map.mp f.masks
  have same (ls : List (Fin f.n)) (pair : ls.Pairwise (fun i j => f.mask i≠f.mask j))
      (lp : p ∈ ls) (lq : q ∈ ls) : p=q := by
    induction ls with
    | nil => simp at lp
    | cons a xs ih =>
      have ⟨head,tail⟩ := List.pairwise_cons.mp pair
      rcases List.mem_cons.mp lp with pa|pt <;> rcases List.mem_cons.mp lq with qa|qt
      · exact pa.trans qa.symm
      · exact False.elim (head q qt (pa ▸ eq))
      · exact False.elim (head p pt (qa ▸ eq.symm))
      · exact ih tail pt qt
  exact same _ h (List.mem_finRange _) (List.mem_finRange _)

theorem RingFamily.node_inj {G : Graph} (f : RingFamily G) (c : G.Cubic) {p q : Fin f.n} {i j : Fin 5}
    (eq : (f.ring p).node i=(f.ring q).node j) : (p,i)=(q,j) := by
  by_cases same : p=q
  · subst q; rw [(f.ring p).uniqueNode _ _ eq]
  · have ne : f.mask p≠f.mask q := fun h => same (f.mask_inj h)
    have h := isolated_vertices c (f.iso p) (f.iso q) ne _ ((f.ring p).nodes _ |>.mpr ⟨i,rfl⟩)
    rw [eq] at h; have active := ((f.ring q).nodes _).mpr ⟨j,rfl⟩; simp_all

noncomputable def RingFamily.owner {G : Graph} (f : RingFamily G) (v : G.Vertex) : Option (Fin f.n × Fin 5) := by
  classical
  exact if h : ∃ t : Fin f.n×Fin 5, (f.ring t.1).node t.2=v then some (Classical.choose h) else none

theorem RingFamily.owner_spec {G : Graph} (f : RingFamily G) (c : G.Cubic) (v : G.Vertex) (p : Fin f.n) (i : Fin 5) :
    f.owner v=some (p,i) ↔ (f.ring p).node i=v := by
  classical
  unfold owner; split
  next h =>
    let t := Classical.choose h
    have node : (f.ring t.1).node t.2=v := Classical.choose_spec h
    constructor
    · intro s; have eq : t=(p,i) := Option.some.inj s; exact (congrArg (fun z : Fin f.n×Fin 5 => (f.ring z.1).node z.2) eq).symm.trans node
    · intro eq; have same := f.node_inj c (node.trans eq.symm); exact congrArg some same
  next h =>
    constructor
    · intro x; contradiction
    · intro x; exact False.elim (h ⟨(p,i),x⟩)

theorem RingFamily.owner_node {G : Graph} (f : RingFamily G) (c : G.Cubic) (p : Fin f.n) (i : Fin 5) :
    f.owner ((f.ring p).node i)=some (p,i) := (f.owner_spec c _ _ _).mpr rfl

theorem RingFamily.owner_region {G : Graph} (f : RingFamily G) (c : G.Cubic) (v : G.Vertex) :
    G.pentagonRegion ((List.finRange f.n).map f.mask) v=(f.owner v).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [pentagonRegion,List.any_eq_true,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,active⟩
    obtain ⟨i,hi⟩ := ((f.ring p).nodes v).mp active; rw [(f.owner_spec c _ _ _).mpr hi]; rfl
  · intro h
    cases eq : f.owner v with
    | none => simp [eq] at h
    | some t =>
      exact ⟨f.mask t.1,⟨t.1,rfl⟩,((f.ring _).nodes _).mpr ⟨t.2,(f.owner_spec c _ _ _).mp eq⟩⟩

noncomputable def RingFamily.rimIndex {G : Graph} (f : RingFamily G) (p : Fin f.n) (e : G.Edge) : Fin 5 := by
  classical
  exact if h : ∃ i,(f.ring p).edge i=e then Classical.choose h else 0

theorem RingFamily.rim_index {G : Graph} (f : RingFamily G) (p : Fin f.n) (i : Fin 5) :
    f.rimIndex p ((f.ring p).edge i)=i := by
  have h : ∃ j,(f.ring p).edge j=(f.ring p).edge i := ⟨i,rfl⟩
  unfold rimIndex; rw [dite_eq_left h]
  exact (f.ring p).uniqueEdge _ _ (Classical.choose_spec h)

noncomputable def RingFamily.kind {G : Graph} (f : RingFamily G) (e : G.Edge) (u v : G.Vertex) : PortEdge (Fin f.n) G.Vertex :=
  match f.owner u,f.owner v with
  | none, none => .exterior
  | some pi,none => .spoke pi.1 pi.2 v
  | none,some qj => .spoke qj.1 qj.2 u
  | some pi,some qj => if pi.1=qj.1 then .rim pi.1 (f.rimIndex pi.1 e) else .link

noncomputable def RingFamily.shape {G : Graph} (f : RingFamily G) (e : G.Edge) := f.kind e (G.tail e) (G.head e)

theorem RingFamily.kind_symm {G : Graph} (f : RingFamily G) (e : G.Edge) (u v : G.Vertex) : f.kind e u v=f.kind e v u := by
  cases a : f.owner u with
  | none => cases b : f.owner v <;> simp [kind,a,b]
  | some t =>
    cases b : f.owner v with
    | none => simp [kind,a,b]
    | some s => by_cases same : t.1=s.1 <;> simp [kind,a,b,same,eq_comm]

theorem RingFamily.shape_across {G : Graph} (f : RingFamily G) {e : G.Edge} {a b : G.Vertex}
    (sp : G.Across e a b) : f.shape e=f.kind e a b := by
  rcases sp with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp [shape,ta,hd,f.kind_symm e b a]

theorem RingFamily.rim_shape {G : Graph} (f : RingFamily G) (c : G.Cubic) (p : Fin f.n) (i : Fin 5) :
    f.shape ((f.ring p).edge i)=.rim p i := by
  rw [f.shape_across ((f.ring p).spans i)]; simp [kind,f.owner_node c,f.rim_index]

theorem RingFamily.far_other {G : Graph} (f : RingFamily G) (c : G.Cubic) {p q : Fin f.n} {i j : Fin 5}
    (h : f.owner ((f.ports p).far i)=some (q,j)) : p≠q := by
  rintro rfl; have node := (f.owner_spec c _ _ _).mp h
  have inside := ((f.ring p).nodes _).mpr ⟨j,node⟩; have outside := f.outside p i; simp_all

theorem RingFamily.port_shape {G : Graph} (f : RingFamily G) (c : G.Cubic) (p : Fin f.n) (i : Fin 5) :
    f.shape ((f.ports p).port i)=
      (if (f.owner ((f.ports p).far i)).isSome then .link else .spoke p i ((f.ports p).far i)) := by
  rw [f.shape_across ((f.ports p).spans i)]
  cases h : f.owner ((f.ports p).far i) with
  | none => simp [kind,f.owner_node c,h]
  | some pair => simp [kind,f.owner_node c,h,f.far_other c h]

end ShortestCycleCover.Graph
