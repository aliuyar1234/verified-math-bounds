import ShortestCycleCover.SmoothingDegree

namespace ShortestCycleCover.Graph

def multiplicityCost {G : Graph} (C : G.Cover) (extra : List G.Edge) :=
  C.length+nsum extra C.multiplicity

namespace Smoothing

variable {G : Graph} (a : Smoothing G)

def route (mate : Option a.graph.Edge) (e : G.Edge) : Option a.graph.Edge :=
  if h : e=a.edge then mate else some (a.index e h)

theorem option_account (xs : List α) (route : α → Option β) (f : β → Nat) :
    nsum xs (fun x => ((route x).map f).getD 1)+(xs.filterMap route).length=
      nsum (xs.filterMap route) f+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : route x <;> simp only [nsum_cons,List.filterMap_cons,h,Option.map_none,Option.map_some,
      Option.getD_none,Option.getD_some,List.length_cons] <;> omega

/-- Smoothing transfers arbitrary integer edge weights and pays for a
    separate loop exactly once per copy. -/
theorem restore (extra : List G.Edge) :
    ∃ ys : List a.graph.Edge, ys.length≤extra.length+1 ∧ ∀ C : a.graph.Cover,
    ∃ B : G.Cover, multiplicityCost B extra+ys.length=multiplicityCost C ys+extra.length+1 := by
  classical
  have pick : ∃ mate : Option a.graph.Edge, ∀ (f : a.graph.Mask) (b : Bool),
      a.residual f a.low=(if a.low=a.far then 0 else ((mate.map f).getD b).toNat) := by
    by_cases loop : a.low=a.far
    · exact ⟨none,fun f _ => by simpa [loop] using a.residual_loop loop f⟩
    · obtain ⟨j,star⟩ := a.mate loop
      exact ⟨some j,fun f _ => by simpa [loop] using a.residual_mate j star f⟩
  obtain ⟨mate,good⟩ := pick
  let route := a.route mate
  let ls := a.edge::extra
  let ys := ls.filterMap route
  refine ⟨ys,?_,fun C => ?_⟩
  · exact List.length_filterMap_le ..
  let prolong := fun (f : a.graph.Mask) (b : Bool) => a.bitLift f ((mate.map f).getD b)
  have parity (f : a.graph.Mask) (b : Bool) (ev : a.graph.Even f) : G.Even (prolong f b) :=
    a.restore_even _ _ ev (good f b)
  have label (f : a.graph.Mask) (b : Bool) (i : G.Edge) : prolong f b i=((route i).map f).getD b := by
    by_cases eq : i=a.edge <;> simp [route,Smoothing.route,prolong,bitLift,eq]
  let B : G.Cover := {
    red := prolong C.red true, green := prolong C.green false, blue := prolong C.blue false
    red_even := parity _ _ C.red_even, green_even := parity _ _ C.green_even, blue_even := parity _ _ C.blue_even
    covers := by
      intro i; simp only [label]
      cases h : route i with
      | none => rfl
      | some j => exact C.covers j }
  have mult (i) : B.multiplicity i=((route i).map C.multiplicity).getD 1 := by
    change (prolong C.red true i).toNat+(prolong C.green false i).toNat+(prolong C.blue false i).toNat=_
    simp only [label]; cases route i <;> rfl
  have kept (i : a.graph.Edge) : B.multiplicity (a.keep.get i)=C.multiplicity i := by
    have eq : route (a.keep.get i)=some i := by
      change (if h : a.keep.get i=a.edge then mate else some (a.index (a.keep.get i) h))=some i
      rw [dite_eq_right (a.get_ne i),a.index_get]
    rw [mult,eq]; rfl
  have base := a.partition B.multiplicity
  change B.length=_ at base
  simp only [kept] at base
  change B.length=C.length+B.multiplicity a.edge at base
  have pay := option_account ls route C.multiplicity
  change nsum ls _+ys.length=nsum ys _+ls.length at pay
  rw [show (fun x => ((route x).map C.multiplicity).getD 1)=B.multiplicity from funext (fun x => (mult x).symm)] at pay
  change B.multiplicity a.edge+nsum extra B.multiplicity+ys.length=nsum ys C.multiplicity+(extra.length+1) at pay
  refine ⟨B,?_⟩; unfold multiplicityCost; omega

end Smoothing

theorem smooth_at {G : Graph} (v : G.Vertex) (two : G.wholeDegree v=2) : Nonempty (Smoothing G) := by
  obtain ⟨e,_,h⟩ := incident_exists (G:=G) (fun _ => true) v (by change 0<G.wholeDegree v; omega)
  rcases (show G.tail e=v ∨ G.head e=v by simpa [incident] using h) with t|h
  · exact ⟨⟨v,G.head e,e,Or.inl ⟨t,rfl⟩,two⟩⟩
  · exact ⟨⟨v,G.tail e,e,Or.inr ⟨rfl,h⟩,two⟩⟩

end ShortestCycleCover.Graph
