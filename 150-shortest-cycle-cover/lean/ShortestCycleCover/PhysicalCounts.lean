import ShortestCycleCover.PhysicalPorts

namespace ShortestCycleCover.Graph
open Cubic

theorem nsum_map_values (xs : List α) (f : α → β) (g : β → Nat) :
    nsum (xs.map f) g=nsum xs (fun a => g (f a)) := by simp [nsum,List.map_map,Function.comp_def]

theorem nsum_flat_values (xs : List α) (f : α → List β) (g : β → Nat) :
    nsum (xs.flatMap f) g=nsum xs (fun a => nsum (f a) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [nsum,List.map_append,List.sum_append] at *; omega

theorem nsum_append_values (xs ys : List α) (g : α → Nat) :
    nsum (xs++ys) g=nsum xs g+nsum ys g := by simp [nsum]

theorem perm_of_sums [DecidableEq α] (ls xs : List α) (same : ∀ w : α → Nat, nsum ls w=nsum xs w) : ls.Perm xs := by
  apply List.perm_iff_count.mpr; intro a
  simpa only [List.count_eq_length_filter,← nsum_bool] using same (fun x => (x==a).toNat)

theorem RingFamily.flags {G : Graph} (f : RingFamily G) (e : G.Edge) :
    ((f.link e=false ∨ f.cross e=false) ∧ (f.outer e=false ∨ f.cross e=false)) := by
  cases a : f.owner (G.tail e) <;> cases b : f.owner (G.head e) <;> simp [link,cross,outer,joins,crosses,exteriorEnds,a,b]

theorem RingFamily.ports_perm {G : Graph} (f : RingFamily G) (c : G.Cubic) (base : Fin f.n) :
    ((List.finRange f.n).flatMap (fun p => (List.finRange 5).map (f.ports p).port)).Perm
      ((f.links base).map Prod.fst++(f.links base).map Prod.fst++G.edges.filter f.cross) := by
  apply perm_of_sums; intro w
  simp only [f.link_edges,nsum_flat_values,nsum_map_values,f.all_ports_sum c,nsum_append_values,sum_filter,← nsum_add]
  apply nsum_congr; intro e _
  cases f.link e <;> cases f.cross e <;> simp <;> omega

theorem RingFamily.external_star_sum {G : Graph} (f : RingFamily G) (c : G.Cubic) (br : G.Bridgeless) (w : G.Edge → Nat) :
    let vs := G.vertices.filter (fun v => !G.pentagonRegion ((List.finRange f.n).map f.mask) v)
    nsum vs (fun v => nsum (G.edges.filter (G.endParity v)) w)=
      nsum G.edges (fun e => ((f.cross e).toNat+2*(f.outer e).toNat)*w e) := by
  let off := fun v => (f.owner v).isNone
  have shore (v : G.Vertex) : (!G.pentagonRegion ((List.finRange f.n).map f.mask) v)=off v := by
    rw [f.owner_region c]; unfold off; cases f.owner v <;> rfl
  simp only [shore,sum_filter]
  have switch (v : G.Vertex) : (if off v then nsum G.edges (fun e => if G.endParity v e then w e else 0) else 0)=
      nsum G.edges (fun e => if off v && G.endParity v e then w e else 0) := by
    cases off v <;> simp [nsum_const]
  simp only [switch,nsum_swap G.vertices G.edges]
  apply nsum_congr; intro e _
  let a := G.tail e; let b := G.head e
  have notLoop : b≠a := cubic_loopless c br e
  have one (v : G.Vertex) : (if off v && G.endParity v e then w e else 0)=
      (if a=v then (off a).toNat*w e else 0)+(if b=v then (off b).toNat*w e else 0) := by
    change (if off v && (decide (a=v) ^^ decide (b=v)) then w e else 0)=_
    by_cases av : a=v <;> by_cases bv : b=v <;> cases ov : off v <;> simp_all
  rw [nsum_congr _ (fun v _ => one v),nsum_add,nsum_pick _ (List.nodup_finRange _) a,
    nsum_pick _ (List.nodup_finRange _) b,ite_eq_left (List.mem_finRange _),ite_eq_left (List.mem_finRange _)]
  change (off a).toNat*w e+(off b).toNat*w e=((crosses (f.owner a) (f.owner b)).toNat+2*(exteriorEnds (f.owner a) (f.owner b)).toNat)*w e
  cases ha : f.owner a <;> cases hb : f.owner b <;> simp [off,ha,hb,crosses,exteriorEnds] <;> omega

theorem RingFamily.exterior_perm {G : Graph} (f : RingFamily G) (c : G.Cubic) (br : G.Bridgeless) :
    ((G.vertices.filter (fun v => !G.pentagonRegion ((List.finRange f.n).map f.mask) v)).flatMap
      (fun v => G.edges.filter (G.endParity v))).Perm
      (G.edges.filter f.cross++f.outsideEdges.map Prod.fst++f.outsideEdges.map Prod.fst) := by
  apply perm_of_sums; intro w
  rw [nsum_flat_values,f.external_star_sum c br w]
  simp only [f.out_edges,nsum_append_values,sum_filter,← nsum_add]
  apply nsum_congr; intro e _; cases f.cross e <;> cases f.outer e <;> simp <;> omega

theorem RingFamily.five_ends {G : Graph} (f : RingFamily G) (c : G.Cubic) (base p : Fin f.n) :
    (f.neighbors p).length+endpointUses ((f.links base).map Prod.snd) p=5 := by
  have recorded : endpointUses ((f.links base).map Prod.snd) p=
      nsum G.edges (fun e => if G.cut (G.verticesOf (f.mask p)) e then (f.link e).toNat else 0) := by
    unfold endpointUses links; rw [nsum_map_values,nsum_map_values,sum_filter]
    apply nsum_congr; intro e _
    simp only [cut,f.vertex_membership c,link,ownerId]
    have formula {k : Nat} (a b : Option (Fin k×Fin 5)) (j root : Fin k) :
        (if joins a b then (decide ((a.map Prod.fst).getD root=j)).toNat+(decide ((b.map Prod.fst).getD root=j)).toNat else 0)=
        (if belongs j a ^^ belongs j b then (joins a b).toNat else 0) := by
      cases a with
      | none => cases b <;> simp [joins]
      | some t =>
        cases b with
        | none => simp [joins]
        | some u =>
          by_cases same : t.1=u.1 <;> by_cases tp : t.1=j <;> by_cases up : u.1=j <;> simp_all [joins,belongs]
    exact formula _ _ _ _
  rw [← f.port_sum] at recorded
  have exterior (i : Fin 5) : (f.link ((f.ports p).port i)).toNat+((f.owner ((f.ports p).far i)).isNone).toNat=1 := by
    have eq := f.port_shape c p i
    have iff := f.link_kind ((f.ports p).port i)
    cases h : f.owner ((f.ports p).far i) <;> simp [h] at eq ⊢ <;> cases on : f.link ((f.ports p).port i) <;> simp_all
  have sum := nsum_congr (List.finRange 5) (fun i _ => exterior i)
  rw [nsum_add,nsum_const,List.length_finRange,← recorded] at sum
  have neighbors : (f.neighbors p).length=nsum (List.finRange 5) (fun i => (f.owner ((f.ports p).far i)).isNone.toNat) := by
    unfold RingFamily.neighbors; rw [← nsum_bool,nsum_map_values]
  rw [neighbors]; omega

theorem count_once [DecidableEq α] (ls : List α) (nd : ls.Nodup) (a : α) :
    (decide (a ∈ ls)).toNat=nsum ls (fun x => (decide (x=a)).toNat) := by
  have eq (x : α) : (decide (x=a)).toNat=if a=x then 1 else 0 := by
    by_cases h : x=a
    · simp [h]
    · simp [h,Ne.symm h]
  rw [nsum_congr _ (fun x _ => eq x),nsum_pick ls nd a]; by_cases h : a ∈ ls <;> simp [h]

theorem RingFamily.capacity {G : Graph} (f : RingFamily G) (c : G.Cubic) (v : G.Vertex) :
    (outerUsers (List.finRange f.n) f.neighbors v).length+endpointUses (f.outsideEdges.map Prod.snd) v≤3 := by
  let w := fun e => ((f.owner v).isNone && f.cross e && G.endParity v e).toNat
  have localWeight (p : Fin f.n) (i : Fin 5) : w ((f.ports p).port i)=
      (if (f.owner ((f.ports p).far i)).isNone then (decide ((f.ports p).far i=v)).toNat else 0) := by
    let a := (f.ring p).node i; let b := (f.ports p).far i; let e := (f.ports p).port i
    have step : G.Across e a b := (f.ports p).spans i
    have portCross : f.cross e=(f.owner b).isNone := by
      rcases step with ⟨ta,hd⟩|⟨ta,hd⟩ <;> unfold cross <;> rw [ta,hd] <;>
        have own : f.owner a=some (p,i) := f.owner_node c _ _ <;> cases f.owner b <;> simp [own,crosses]
    have cut := step.cut_eq (fun z => decide (z=v))
    change G.endParity v e=_ at cut
    change ((f.owner v).isNone && f.cross e && G.endParity v e).toNat=if (f.owner b).isNone then (decide (b=v)).toNat else 0
    rw [portCross,cut]
    by_cases av : a=v
    · have h : f.owner v=some (p,i) := av ▸ f.owner_node c p i
      by_cases bv : b=v <;> simp_all
    · by_cases bv : b=v
      · subst v; cases f.owner b <;> simp [av]
      · simp [av,bv]
  have users : (outerUsers (List.finRange f.n) f.neighbors v).length=nsum G.edges (fun e => (2*(f.link e).toNat+(f.cross e).toNat)*w e) := by
    rw [← f.all_ports_sum c]; unfold outerUsers; rw [← nsum_bool]; apply nsum_congr; intro p _
    have nd : (f.neighbors p).Nodup := List.filter_sublist.nodup
      ((List.nodup_finRange _).map (f.ports p).far (fun _ _ ne eq => ne (f.uniqueFar _ _ _ eq)))
    rw [count_once _ nd]; unfold RingFamily.neighbors; rw [sum_filter,nsum_map_values]
    exact nsum_congr _ (fun i _ => (localWeight p i).symm)
  unfold endpointUses outsideEdges
  rw [nsum_map_values,nsum_map_values,sum_filter,users,← nsum_add,← c v]
  change nsum G.edges _ ≤ nsum G.edges (fun e => G.incidences v e)
  apply nsum_mono; intro e _
  have flags := f.flags e
  unfold w endParity cut incidences
  cases l : f.link e <;> cases k : f.cross e <;> cases o : f.outer e <;>
    cases (f.owner v).isNone <;> by_cases a : G.tail e=v <;> by_cases b : G.head e=v <;> simp_all

end ShortestCycleCover.Graph
