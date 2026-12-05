import ShortestCycleCover.OriginalDiscounts
import ShortestCycleCover.RankReserves
import ShortestCycleCover.ForestSlots
import ShortestCycleCover.OmittedVertices
import ShortestCycleCover.PentagonIncidence

namespace ShortestCycleCover.Graph

noncomputable def untouchedGroup (Q : Graph) (T : Q.Mask) (vs : List Q.Vertex) := vs.all (fun v => !Q.touched T v)

theorem clean_vertex {Q : Graph} {T : Q.Mask} {vs : List Q.Vertex} (clean : Q.untouchedGroup T vs=true)
    {v : Q.Vertex} (mem : v ∈ vs) : Q.degree T v=0 := by
  have h := List.all_eq_true.mp clean v mem; simpa [touched] using h

theorem untouched_membership {Q : Graph} {T : Q.Mask} {vs : List Q.Vertex} (clean : Q.untouchedGroup T vs=true)
    (w : Q.Vertex) : Q.representative T w ∈ vs ↔ w ∈ vs := by
  constructor
  · intro h; have z := clean_vertex clean h
    have eq := (untouched_rep T (Q.representative T w) z w).mp rfl
    exact eq.symm ▸ h
  · intro h; have self := (untouched_rep T w (clean_vertex clean h) w).mpr rfl
    simpa [self] using h

theorem untouched_cut {Q : Graph} {T : Q.Mask} {vs : List Q.Vertex} (clean : Q.untouchedGroup T vs=true) :
    (Q.collapse T).cut (nodeSet (Q:=Q) vs)=Q.cut (nodeSet (Q:=Q) vs) := by
  funext e; simp only [cut,nodeSet,untouched_membership clean]

theorem untouched_mask_degree {Q : Graph} (T A : Q.Mask) (v : Q.Vertex) (hz : Q.degree T v=0) :
    (Q.collapse T).degree A v=Q.degree A v := by
  unfold degree; apply nsum_congr; intro e _; simp [collapse,untouched_rep T v hz]

theorem untouched_incident {Q : Graph} (T : Q.Mask) (v : Q.Vertex) (hz : Q.degree T v=0) (e : Q.Edge) :
    (Q.collapse T).incident v e=Q.incident v e := by simp [incident,collapse,untouched_rep T v hz]

theorem part_boundary {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (v : Fin z.n) {e : H.Edge} (off : z.part v e=false)
    (touch : (H.verticesOf (z.part v) (H.tail e) || H.verticesOf (z.part v) (H.head e))=true) :
    F e=false ∧ z.graph.incident v e=true := by
  have vertex (w : H.Vertex) : H.verticesOf (z.part v) w=decide (z.atVertex w=v) := by
    by_cases iv : z.atVertex w=v <;> simp [verticesOf,z.part_degree,iv,reg]
  have ends : z.atVertex (H.tail e)=v ∨ z.atVertex (H.head e)=v := by simpa [vertex] using touch
  refine ⟨?_,by simpa [incident,FactorQuotient.graph] using ends⟩
  cases h : F e with
  | false => rfl
  | true =>
    have same := z.same e h; have idx : z.atVertex (H.tail e)=v := by grind
    simp [FactorQuotient.part,h,idx] at off

def missingFlag (cs : List Color) (j : Fin 6) (a : Color) := cs.any (fun b => decide (shuffle j b=a))

theorem missing_count (cs : List Color) (nd : cs.Nodup) (j : Fin 6) (a : Color) :
    (missingFlag cs j a).toNat=nsum cs (fun b => (decide (shuffle j b=a)).toNat) := by
  apply disjoint_any cs nd; intro x _ y _ ne hx; apply decide_eq_false
  intro hy; exact ne (shuffle_injective _ _ _ ((of_decide_eq_true hx).trans hy.symm))

theorem missing_closed {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (T : H.Mask) (q : H.Flow) (j : Fin 6)
    (t : (z.graph.collapse T).Flow) (pruned : PrunedFrom (projectFlow (G:=z.graph) T (paintInterior z q j)) t)
    (vs : List (Fin z.n)) (clean : z.graph.untouchedGroup T vs=true) (cs : List Color)
    (absent : ∀ a ∈ cs, ∀ e,z.graph.cut (nodeSet (Q:=z.graph) vs) e=true → label q e≠a)
    (a : Color) (ne : a≠blueColor) (flag : missingFlag cs j a=true) :
    (z.graph.collapse T).closedGroup (colorEdges t a) (nodeSet (Q:=z.graph) vs) := by
  obtain ⟨b,hb,hb'⟩ := List.any_eq_true.mp flag
  have per : shuffle j b=a := of_decide_eq_true hb'
  intro e he
  rw [untouched_cut clean]
  cases crossing : z.graph.cut (nodeSet (Q:=z.graph) vs) e with
  | false => rfl
  | true =>
    have paint := pruned_subcolor pruned ne e he
    change decide (label (paintInterior z q j) e=a)=true at paint
    have same := of_decide_eq_true paint
    rw [paint_label] at same
    cases on : F e with
    | true => simp [on,Ne.symm ne] at same
    | false =>
      rw [on] at same
      exact False.elim (absent b hb e crossing (shuffle_injective _ _ _ (same.trans per.symm)))

theorem six_start_two {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (T : H.Mask) (q : H.Flow) (j : Fin 6)
    (v : Fin z.n) (clean : z.graph.degree T v=0)
    (two : ∀ a : Color, a≠(false,false) → z.graph.degree (fun e => !F e && decide (label q e=a)) v≤2)
    (a : Color) (allowed : a=redColor ∨ a=greenColor) :
    (z.graph.collapse T).degree (colorEdges (projectFlow (G:=z.graph) T (paintInterior z q j)) a) v≤2 := by
  have ne : a≠blueColor := by rcases allowed with rfl|rfl <;> decide
  have nz : a≠(false,false) := by rcases allowed with rfl|rfl <;> decide
  obtain ⟨b,bnz,bval⟩ := shuffle_preimage j a nz
  have eq : colorEdges (projectFlow (G:=z.graph) T (paintInterior z q j)) a=(fun e => !F e && decide (label q e=b)) := by
    funext e
    change decide (label (paintInterior z q j) e=a)=_
    rw [paint_label]
    cases h : F e with
    | true => simp [Ne.symm ne]
    | false =>
      have iff : shuffle j (label q e)=a ↔ label q e=b :=
        ⟨fun h => shuffle_injective _ _ _ (h.trans bval.symm),fun h => h ▸ bval⟩
      simp [iff]
  rw [eq,untouched_mask_degree _ _ _ clean]; exact two b bnz

theorem six_keep_or_reserve {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (D T : H.Mask) (q : H.Flow) (ext : ∀ e,F e=false → q.support e=true) (j : Fin 6)
    (t : (z.graph.collapse T).Flow) (pruned : PrunedFrom (projectFlow (G:=z.graph) T (paintInterior z q j)) t) (lift : MergedLift z D T t)
    (v : Fin z.n) (clean : z.graph.degree T v=0) (six : H.size (z.part v)=6)
    (two : ∀ a : Color, a≠(false,false) → z.graph.degree (fun e => !F e && decide (label q e=a)) v≤2)
    (parity : ∀ a : Color,a≠(false,false) → classCount (z.part v) q a%2=zeros (z.part v) q%2) :
    (z.graph.collapse T).degree (colorEdges t redColor) v=0 ∨
    (z.graph.collapse T).degree (colorEdges t greenColor) v=0 ∨ usedOn (z.part v) lift.bit+1≤H.size (z.part v)/2 := by
  let Q := z.graph.collapse T
  let pre := projectFlow (G:=z.graph) T (paintInterior z q j)
  by_cases changed : ∃ e,Q.incident v e=true ∧ label t e≠label pre e
  · rcases six_color_loss pruned (paint_full z q ext j) v (six_start_two z T q j v clean two) changed with red|green
    · exact Or.inl red
    · exact Or.inr (Or.inl green)
  · have boundary (e : H.Edge) (he : z.part v e=false)
        (hit : (H.verticesOf (z.part v) (H.tail e) || H.verticesOf (z.part v) (H.head e))=true) :
        (palette q j).snd e=lift.initial.snd e := by
      obtain ⟨off,inc⟩ := part_boundary z reg v he hit
      have untreated : T e=false := by
        cases h : T e with
        | false => rfl
        | true =>
          have both := z.graph.degree_hits_end h
          rcases (show z.graph.tail e=v ∨ z.graph.head e=v by simpa [incident] using inc) with ta|hd <;> grind
      have on : Q.incident v e=true := (untouched_incident (Q:=z.graph) T v clean e).trans inc
      have unchanged : label t e=label pre e := by
        by_cases eq : label t e=label pre e
        · exact eq
        · exact False.elim (changed ⟨e,on,eq⟩)
      have val : label pre e=label (palette q j) e := by
        change label (paintInterior z q j) e=_; rw [paint_label,off,palette_label]; rfl
      exact congrArg Prod.snd ((lift.agreement e off untreated).trans (unchanged.trans val)).symm
    have even := unchanged_six_parity (z.circuit reg v) six (palette q j).snd lift.initial.snd
      (palette q j).snd_even lift.initial.snd_even boundary (original_six_bit _ q j parity)
    have cap := lift.short v
    rcases lift.complement v with eq|sum <;> exact Or.inr (Or.inr (by omega))

end ShortestCycleCover.Graph
