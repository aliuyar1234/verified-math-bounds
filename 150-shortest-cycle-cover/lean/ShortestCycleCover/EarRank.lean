import ShortestCycleCover.CircuitExistence
import ShortestCycleCover.CleanCenters
import ShortestCycleCover.MarkedRank

namespace ShortestCycleCover

theorem finite_injection {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (nd : xs.Nodup) (f : α → β) (into : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a=f b → a=b) : xs.length ≤ ys.length := by
  have mapped : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail (fun x hx => into x (by simp [hx])) (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
      intro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
      have := inj b (by simp [hb]) a (by simp) eq
      exact fresh (this ▸ hb)
  have bound := Cubic.witness_count (xs.map f) mapped (ys.map fun y => [y]) (by
    intro b hb; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨[f a],List.mem_map.mpr ⟨f a,into a ha,rfl⟩,by simp⟩)
  have sum : nsum (ys.map (fun y => [y])) List.length=ys.length := by
    change (ys.map (fun y => [y]) |>.map List.length).sum=_
    rw [List.map_map]; exact (nsum_const ys 1).trans (Nat.one_mul _)
  rw [sum,List.length_map] at bound; exact bound

namespace Graph

noncomputable def activeRep (G : Graph) (R : G.Mask) (v : G.Vertex) : Bool := decide (G.representative R v=v)
noncomputable def representatives (G : Graph) (R : G.Mask) := G.vertices.filter (G.activeRep R)

theorem rep_congr {G : Graph} {R : G.Mask} {a b : G.Vertex} (h : (G.fiberSetoid R).r a b) :
    G.representative R a=G.representative R b :=
  congrArg (fun q : Quotient (G.fiberSetoid R) => Classical.choose (Quotient.exists_rep q)) (Quotient.sound h)

theorem rep_coarsen {G : Graph} {R J : G.Mask} (sub : Submask R J) (v : G.Vertex) :
    G.representative J (G.representative R v)=G.representative J v := by
  apply rep_congr; intro S closed
  exact G.representative_closed R v S (fun e he => closed e (sub e he))

theorem ear_rank_change (G : Graph) (R C : G.Mask) (circ : (G.collapse R).Circuit C) :
    (G.representatives (unionMask C R)).length + (G.size C-1) ≤ (G.representatives R).length := by
  let Q := G.collapse R
  let J := unionMask C R
  let on := Q.verticesOf C
  have sub : Submask R J := fun e he => by simp [J,unionMask,he]
  have coarse := fun v => rep_coarsen sub v
  obtain ⟨edge,hit⟩ := (G.size_positive_iff C).mp circ.1
  let u := Q.tail edge
  have onU : on u=true := (Q.internal_edges _ _ hit).1
  have onActive (v : G.Vertex) (hv : on v=true) : G.activeRep R v=true := by
    obtain ⟨e,he,incident⟩ := incident_exists C (G:=Q) v (of_decide_eq_true hv)
    simp only [Graph.incident,Bool.or_eq_true,decide_eq_true_eq] at incident
    rcases incident with eq|eq <;> rw [← eq] <;> exact decide_eq_true (G.representative_idem R _)
  have merged (a b : G.Vertex) (ha : on a=true) (hb : on b=true) :
      G.representative J a=G.representative J b := by
    apply rep_congr; intro S closed
    have oldClosed := fun e he => closed e (sub e he)
    have inside (e : Q.Edge) (he : C e=true) : Q.cut S e=false := by
      have old := closed e (show J e=true by simp [J,unionMask,he])
      change (S (G.representative R (G.tail e)) ^^ S (G.representative R (G.head e)))=false
      rw [G.representative_closed R _ S oldClosed,G.representative_closed R _ S oldClosed]
      exact old
    have two (v : G.Vertex) (h : on v=true) : Q.degree C v=2 := by
      have positive : 0<Q.degree C v := of_decide_eq_true h
      have d := circ.2.1 v; change Q.degree C v=0 ∨ Q.degree C v=2 at d; omega
    rcases circ.2.2 S inside with h|h <;> rw [h a (two a ha), h b (two b hb)]
  let oldOutside := G.vertices.filter (fun v => G.activeRep R v && !on v)
  let pick := fun v => if on (G.representative R v) then u else G.representative R v
  have back (v : G.Vertex) (h : v ∈ G.representatives J) :
      G.representative J (pick v)=v := by
    have eq : G.representative J v=v := of_decide_eq_true (List.mem_filter.mp h).2
    cases hv : on (G.representative R v) with
    | false => simpa [pick,hv] using (coarse v).trans eq
    | true => simpa [pick,hv] using (merged _ _ onU hv).trans ((coarse v).trans eq)
  have bound := finite_injection (G.representatives J) (u::oldOutside)
    (List.filter_sublist.nodup (List.nodup_finRange _)) pick (by
      intro v _
      cases hv : on (G.representative R v) with
      | true => simp [pick,hv]
      | false => apply List.mem_cons_of_mem; simp [pick,hv,oldOutside,activeRep,G.representative_idem]) (by
      intro a ha b hb eq; exact (back a ha).symm.trans ((congrArg (G.representative J) eq).trans (back b hb)))
  have split : oldOutside.length+(G.vertices.filter on).length=(G.representatives R).length := by
    unfold oldOutside representatives; simp only [← nsum_bool,← nsum_add]
    apply nsum_congr; intro v _
    cases h : on v <;> cases a : G.activeRep R v <;> have := onActive v <;> simp_all
  have order : (G.vertices.filter on).length=G.size C := Q.circuit_order C circ
  change (G.representatives J).length+_ ≤ _
  rw [List.length_cons] at bound
  have pos := circ.1; change 0<G.size C at pos; omega

end Graph
end ShortestCycleCover
