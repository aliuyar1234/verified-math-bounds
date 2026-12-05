import ShortestCycleCover.RingFamily

namespace ShortestCycleCover.Graph
open Cubic

variable {n : Nat}

def belongs (p : Fin n) (x : Option (Fin n×Fin 5)) : Bool :=
  x.any (fun t => decide (t.1=p))

def joins (x y : Option (Fin n×Fin 5)) : Bool :=
  match x,y with | some t,some u => decide (t.1≠u.1) | _,_ => false

def crosses (x y : Option (Fin n×Fin 5)) := x.isSome ^^ y.isSome

def exteriorEnds (x y : Option (Fin n×Fin 5)) := !x.isSome && !y.isSome

theorem single_index (p : Fin n) : nsum (List.finRange n) (fun q => (decide (p=q)).toNat)=1 := by
  have eq (q : Fin n) : (decide (p=q)).toNat=if p=q then 1 else 0 := by by_cases h : p=q <;> simp [h]
  simp only [eq,nsum_pick _ (List.nodup_finRange _) p,List.mem_finRange,↓reduceIte]

theorem endpoint_spokes (x y : Option (Fin n×Fin 5)) :
    nsum (List.finRange n) (fun p => (belongs p x ^^ belongs p y).toNat)=2*(joins x y).toNat+(crosses x y).toNat := by
  cases x with
  | none => cases y <;> simp [belongs,joins,crosses,nsum_const,single_index]
  | some t =>
    cases y with
    | none => simp [belongs,joins,crosses,single_index]
    | some u =>
      by_cases same : t.1=u.1
      · simp [belongs,joins,crosses,same,nsum_const]
      · have row (p : Fin n) : ((decide (t.1=p)) ^^ (decide (u.1=p))).toNat =
            (decide (t.1=p)).toNat+(decide (u.1=p)).toNat := by
          by_cases h : t.1=p <;> by_cases k : u.1=p <;> simp_all
        simp [belongs,joins,crosses,same,row,nsum_add,single_index]

theorem RingFamily.vertex_membership {G : Graph} (f : RingFamily G) (c : G.Cubic) (p : Fin f.n) (v : G.Vertex) :
    G.verticesOf (f.mask p) v=belongs p (f.owner v) := by
  apply Bool.eq_iff_iff.mpr
  rw [(f.ring p).nodes]
  cases h : f.owner v with
  | none =>
    simp [belongs]; intro i hi; have a := (f.owner_spec c _ _ _).mpr hi; simp_all
  | some t =>
    simp only [belongs,Option.any_some,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩; have a := (f.owner_spec c _ _ _).mpr hi; rw [h] at a
      exact congrArg Prod.fst (Option.some.inj a)
    · intro eq; obtain ⟨q,j⟩ := t; change q=p at eq; subst q; exact ⟨j,(f.owner_spec c _ _ _).mp h⟩

noncomputable def RingFamily.link {G : Graph} (f : RingFamily G) (e : G.Edge) := joins (f.owner (G.tail e)) (f.owner (G.head e))
noncomputable def RingFamily.cross {G : Graph} (f : RingFamily G) (e : G.Edge) := crosses (f.owner (G.tail e)) (f.owner (G.head e))
noncomputable def RingFamily.outer {G : Graph} (f : RingFamily G) (e : G.Edge) := exteriorEnds (f.owner (G.tail e)) (f.owner (G.head e))

theorem RingFamily.port_sum {G : Graph} (f : RingFamily G) (p : Fin f.n) (w : G.Edge → Nat) :
    nsum (List.finRange 5) (fun i => w ((f.ports p).port i))=
      nsum G.edges (fun e => if G.cut (G.verticesOf (f.mask p)) e then w e else 0) := by
  obtain ⟨g,ports,side⟩ := (f.ports p).five_spokes (f.iso p).1 (f.outside p)
  have cutPort := g.border
  rw [ports,side] at cutPort
  have h := nsum_perm cutPort w
  rw [sum_filter] at h; simpa [nsum,List.map_map,Function.comp_def] using h.symm

theorem RingFamily.all_ports_sum {G : Graph} (f : RingFamily G) (c : G.Cubic) (w : G.Edge → Nat) :
    nsum (List.finRange f.n) (fun p => nsum (List.finRange 5) (fun i => w ((f.ports p).port i)))=
    nsum G.edges (fun e => (2*(f.link e).toNat+(f.cross e).toNat)*w e) := by
  simp only [f.port_sum,nsum_swap (List.finRange f.n) G.edges]
  apply nsum_congr; intro e _
  let a := f.owner (G.tail e); let b := f.owner (G.head e)
  have rule (p : Fin f.n) : (if G.cut (G.verticesOf (f.mask p)) e then w e else 0)=
      w e*(belongs p a ^^ belongs p b).toNat := by
    unfold cut; simp only [f.vertex_membership c]; change (if (belongs p a ^^ belongs p b) then w e else 0)=_
    cases belongs p a <;> cases belongs p b <;> simp
  rw [nsum_congr _ (fun p _ => rule p),nsum_scale,endpoint_spokes]
  exact Nat.mul_comm _ _

end ShortestCycleCover.Graph
