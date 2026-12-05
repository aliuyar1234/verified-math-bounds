import ShortestCycleCover.MarkedMatching
import ShortestCycleCover.OriginalDiscounts

namespace ShortestCycleCover.Graph

def matchingColor {H : Graph} (F : H.Mask) (q : H.Flow) (a : Color) : H.Mask :=
  fun e => !F e && decide (label q e=a)

theorem FactorQuotient.matching_is_order {H : Graph} {F : H.Mask} (z : FactorQuotient H F)
    (c : H.Cubic) (reg : ∀ v,H.degree F v=2) (i : Fin z.n) : z.graph.degree (complement F) i=H.size (z.part i) := by
  have m (v : H.Vertex) : H.degree (complement F) v=1 := by have := c v; have := reg v; have := complement_degree F v; omega
  have length := H.circuit_order _ (z.circuit reg i)
  rw [funext (z.part_vertices reg i)] at length
  exact (z.matching_degree _ m i).trans length

theorem FactorQuotient.no_short_odd {H : Graph} {F : H.Mask} (z : FactorQuotient H F)
    (c : H.Cubic) (reg : ∀ v,H.degree F v=2) (odd : H.OddFiveAfter F) (i : Fin z.n) :
    H.size (z.part i)≠1 ∧ H.size (z.part i)≠3 := by
  let S := fun v => decide (z.atVertex v=i)
  have closed (e : H.Edge) (he : F e=true) : H.cut S e=false := by simp [S,Graph.cut,z.same e he]
  have no := odd S closed
  have m (v : H.Vertex) : H.degree (complement F) v=1 := by have := c v; have := reg v; have := complement_degree F v; omega
  have cut := regular_cut m S
  have crosses : H.crossing (complement F) S=H.size (H.cut S) := by
    unfold crossing; apply congrArg H.size; funext e
    cases h : F e with
    | false => simp [complement,h]
    | true => simp [complement,h,closed e h]
  rw [crosses,Nat.one_mul] at cut
  have order := H.circuit_order _ (z.circuit reg i)
  rw [funext (z.part_vertices reg i)] at order; change (H.vertices.filter S).length=_ at order; omega

theorem color_incidences {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow)
    (live : ∀ e,F e=false → q.support e=true) (v : Fin z.n) :
    let d := fun a => z.graph.degree (matchingColor (H:=H) F q a) v
    d redColor+d greenColor+d blueColor=z.graph.degree (complement F) v ∧
      (d redColor+d greenColor)%2=0 ∧ (d redColor+d blueColor)%2=0 := by
  let d := fun a => z.graph.degree (matchingColor (H:=H) F q a) v
  have first : d redColor+d greenColor=z.graph.degree (fun e => !F e && q.fst e) v := by
    unfold d degree; change nsum H.edges _+nsum H.edges _=nsum H.edges _; rw [← nsum_add]; apply nsum_congr; intro e _
    cases h : F e <;> cases a : q.fst e <;> cases b : q.snd e <;> simp [matchingColor,label,redColor,greenColor,h,a,b]
  have second : d redColor+d blueColor=z.graph.degree (fun e => !F e && q.snd e) v := by
    unfold d degree; change nsum H.edges _+nsum H.edges _=nsum H.edges _; rw [← nsum_add]; apply nsum_congr; intro e _
    cases h : F e <;> cases a : q.fst e <;> cases b : q.snd e <;> simp [matchingColor,label,redColor,blueColor,h,a,b]
  have trim (f : H.Mask) (ef : H.Even f) : z.graph.Even (fun e => !F e && f e) := by
    intro w
    have eq (e : H.Edge) : ((!F e && f e) && z.graph.endParity w e)=(f e && z.graph.endParity w e) := by
      cases h : F e with
      | false => simp
      | true => simp [endParity,cut,FactorQuotient.graph,z.same e h]
    simp only [eq]; exact z.project _ ef w
  refine ⟨?_,?_,?_⟩
  · change d redColor+d greenColor+d blueColor=_
    rw [first]; unfold d degree; change nsum H.edges _+nsum H.edges _=nsum H.edges _
    rw [← nsum_add]; apply nsum_congr; intro e _; have nz := live e
    cases h : F e <;> cases a : q.fst e <;> cases b : q.snd e <;> simp_all [matchingColor,label,Flow.support,blueColor,complement]
  · change (d redColor+d greenColor)%2=0; rw [first]; exact (z.graph.even_iff_degree _).mp (trim _ q.fst_even) v
  · change (d redColor+d blueColor)%2=0; rw [second]; exact (z.graph.even_iff_degree _).mp (trim _ q.snd_even) v

theorem singleton_missing {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) (v : Fin z.n) {a : Color}
    (zero : z.graph.degree (matchingColor (H:=H) F q a) v=0) :
    ∀ e,z.graph.cut (nodeSet (Q:=z.graph) [v]) e=true → label q e≠a := by
  intro e cut eq
  have off : F e=false := by
    cases use : F e with
    | false => rfl
    | true => simp [Graph.cut,FactorQuotient.graph,z.same e use] at cut
  have chosen : matchingColor (H:=H) F q a e=true := by simp [matchingColor,off,eq]
  have ends := z.graph.degree_hits_end chosen
  have side : z.graph.tail e=v ∨ z.graph.head e=v := by
    change (decide (z.graph.tail e ∈ [v]) ^^ decide (z.graph.head e ∈ [v]))=true at cut
    by_cases t : z.graph.tail e=v <;> by_cases h : z.graph.head e=v <;> simp_all
  rcases side with t|h <;> grind

theorem no_missing_incidence {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (q : H.Flow) (v : Fin z.n) (a : Color) (missing : H.MissingIncident F (z.part v) q a) :
    z.graph.degree (matchingColor (H:=H) F q a) v=0 := by
  apply nsum_zero; intro e _
  cases on : matchingColor (H:=H) F q a e with
  | false => simp
  | true =>
    obtain ⟨off,color⟩ := (Bool.and_eq_true _ _).mp on
    have same : label q e=a := of_decide_eq_true color
    have f0 : F e=false := by simpa using off
    have t : z.atVertex (H.tail e)≠v := by
      intro h; exact missing e f0 (by simp [z.part_vertices reg,h]) same
    have h : z.atVertex (H.head e)≠v := by
      intro he; exact missing e f0 (by simp [z.part_vertices reg,he]) same
    simp [FactorQuotient.graph,t,h]

theorem short_discount {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (c : H.Cubic) (reg : ∀ v,H.degree F v=2)
    (data : GoodFlowData H F) (v : Fin z.n) (small : H.size (z.part v) ∈ [2,4,6]) :
    ∃ g : OriginalDiscount z data.q, g.vertices=[v] ∧ (if H.size (z.part v)=2 then 2 else 1)≤g.value := by
  let d := fun a => z.graph.degree (matchingColor (H:=H) F data.q a) v
  let ℓ := H.size (z.part v)
  let cols := [redColor,greenColor,blueColor].filter (fun a => decide (d a=0))
  have counts := color_incidences z data.q data.exterior v
  change d redColor+d greenColor+d blueColor=_ ∧ (d redColor+d greenColor)%2=0 ∧ (d redColor+d blueColor)%2=0 at counts
  rw [z.matching_is_order c reg] at counts
  have lengths : ℓ=2 ∨ ℓ=4 ∨ ℓ=6 := by simpa [ℓ] using small
  have nd : cols.Nodup := List.filter_sublist.nodup (by decide : [redColor,greenColor,blueColor].Nodup)
  have colors (a : Color) (ne : a≠(false,false)) : a=redColor ∨ a=greenColor ∨ a=blueColor := by
    obtain ⟨x,y⟩ := a; cases x <;> cases y <;> simp_all [redColor,greenColor,blueColor]
  have live (a : Color) (ha : a ∈ cols) : a≠(false,false) := by
    obtain ⟨inList,_⟩ := List.mem_filter.mp ha
    rcases (show a=redColor ∨ a=greenColor ∨ a=blueColor by simpa using inList) with rfl|rfl|rfl <;> decide
  have sum : d redColor+d greenColor+d blueColor=ℓ := counts.1
  by_cases none : d redColor≠0 ∧ d greenColor≠0 ∧ d blueColor≠0
  · have six : ℓ=6 := by omega
    have bound (a : Color) (nz : a≠(false,false)) : d a≤2 := by rcases colors a nz with rfl|rfl|rfl <;> omega
    have fac : H.FactorCircuit F (z.part v) := ⟨z.circuit reg v,fun _ h => ((Bool.and_eq_true _ _).mp h).1⟩
    rcases data.six (z.part v) fac six with ⟨a,nz,miss⟩|parity
    · have zero : d a=0 := no_missing_incidence z reg data.q v a miss
      rcases colors a nz with rfl|rfl|rfl <;> omega
    · exact ⟨.six v six bound parity,rfl,by change (if ℓ=2 then 2 else 1)≤1; simp [six]⟩
  · have sizes : cols.length≤2 ∧ (if ℓ=2 then 2 else 1)≤cols.length := by
      by_cases r : d redColor=0 <;> by_cases g : d greenColor=0 <;> by_cases b : d blueColor=0 <;>
        simp [cols,r,g,b] <;> (try split) <;> omega
    exact ⟨.missing [v] ⟨v,by simp⟩ cols nd live sizes.1 (fun a ha => singleton_missing z data.q v
      (of_decide_eq_true (List.mem_filter.mp ha).2)),rfl,sizes.2⟩

end ShortestCycleCover.Graph
