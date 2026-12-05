import ShortestCycleCover.ProjectedA
import ShortestCycleCover.GoodFlow
import ShortestCycleCover.CircuitContraction

namespace ShortestCycleCover.Graph

def removedColor {G : Graph} (q t : G.Flow) (a : Color) : G.Mask :=
  fun e => colorEdges q a e && !colorEdges t a e

theorem pruned_subcolor {G : Graph} {q t : G.Flow} (pruned : PrunedFrom q t) {a : Color} (ne : a≠blueColor) :
    Submask (colorEdges t a) (colorEdges q a) := by
  intro e h; have same : label t e=a := of_decide_eq_true h
  rcases pruned e with before|blue
  · exact decide_eq_true (before.symm.trans same)
  · exact False.elim (ne (same.symm.trans blue))

theorem removed_even {G : Graph} {q t : G.Flow} (pruned : PrunedFrom q t) (full : ∀ i, q.support i=true)
    (a : Color) (color : a=redColor ∨ a=greenColor) : G.Even (removedColor q t a) := by
  have formula (u v : Color) (live : (u.1 || u.2)=true) (change : v=u ∨ v=blueColor) :
      ((decide (u=redColor) && !decide (v=redColor))=((u.1 ^^ u.2) ^^ (v.1 ^^ v.2))) ∧
      ((decide (u=greenColor) && !decide (v=greenColor))=(u.2 ^^ v.2)) := by
    obtain ⟨a,b⟩ := u; obtain ⟨c,d⟩ := v
    revert live change; cases a <;> cases b <;> cases c <;> cases d <;> decide
  rcases color with rfl|rfl
  · have eq := funext (fun i => (formula (label q i) (label t i) (full i) (pruned i)).1)
    change G.Even (fun i => decide (label q i=redColor) && !decide (label t i=redColor))
    rw [eq]; exact even_xor (even_xor q.fst_even q.snd_even) (even_xor t.fst_even t.snd_even)
  · have eq := funext (fun i => (formula (label q i) (label t i) (full i) (pruned i)).2)
    change G.Even (fun i => decide (label q i=greenColor) && !decide (label t i=greenColor))
    rw [eq]; exact even_xor q.snd_even t.snd_even

theorem color_degree_split {G : Graph} {q t : G.Flow} (pruned : PrunedFrom q t) {a : Color} (ne : a≠blueColor)
    (v : G.Vertex) : G.degree (colorEdges t a) v+G.degree (removedColor q t a) v=G.degree (colorEdges q a) v := by
  unfold degree; change nsum G.edges _+nsum G.edges _=nsum G.edges _
  rw [← nsum_add]; apply nsum_congr; intro e _
  have sub := pruned_subcolor pruned ne e
  cases h : colorEdges q a e <;> cases k : colorEdges t a e <;> simp_all [removedColor]

/-- At a six-circuit with all three initial colors, losing an incidence of a
    forest color isolates that vertex in the corresponding pruned forest. -/
theorem six_color_loss {G : Graph} {q t : G.Flow} (pruned : PrunedFrom q t) (full : ∀ i, q.support i=true)
    (v : G.Vertex) (two : ∀ a, a=redColor ∨ a=greenColor → G.degree (colorEdges q a) v≤2)
    (change : ∃ e, G.incident v e=true ∧ label t e≠label q e) :
    G.degree (colorEdges t redColor) v=0 ∨ G.degree (colorEdges t greenColor) v=0 := by
  obtain ⟨e,inc,diff⟩ := change
  have blue := (pruned e).resolve_left diff
  have old : label q e=redColor ∨ label q e=greenColor := by
    have nz := full e
    have ne : label q e≠blueColor := fun eq => diff (blue.trans eq.symm)
    cases a : q.fst e <;> cases b : q.snd e <;> simp_all [label,Flow.support,redColor,greenColor,blueColor]
  have lose (a : Color) (ok : a=redColor ∨ a=greenColor) (h : label q e=a) : G.degree (colorEdges t a) v=0 := by
    have ne : a≠blueColor := by rcases ok with rfl|rfl <;> decide
    have hit : removedColor q t a e=true := by simp [removedColor,colorEdges,h,blue,Ne.symm ne]
    have ends := G.degree_hits_end hit
    have pos : 0<G.degree (removedColor q t a) v := by
      rcases (show G.tail e=v ∨ G.head e=v by simpa [incident] using inc) with ta|hd
      · exact ta ▸ ends.1
      · exact hd ▸ ends.2
    have even := (G.even_iff_degree _).mp (removed_even pruned full a ok) v
    have sum := color_degree_split pruned ne v; have cap := two _ ok; omega
  exact old.elim (fun h => Or.inl (lose _ (Or.inl rfl) h)) (fun h => Or.inr (lose _ (Or.inr rfl) h))

theorem restrict_to_circuit {G : Graph} {C : G.Mask} (f : G.Mask) (ef : G.Even f)
    (boundary : ∀ e, C e=false → (G.verticesOf C (G.tail e) || G.verticesOf C (G.head e))=true → f e=false) :
    G.Even (fun e => C e && f e) := by
  apply (G.even_iff_degree _).mpr; intro v
  by_cases on : G.verticesOf C v=true
  · have eq : G.degree (fun e => C e && f e) v=G.degree f v := by
      unfold degree; apply nsum_congr; intro e _
      cases ce : C e with
      | true => simp [ce]
      | false =>
        by_cases hit : G.tail e=v ∨ G.head e=v
        · have touching : (G.verticesOf C (G.tail e) || G.verticesOf C (G.head e))=true := by
            rcases hit with h|h <;> simp [h,on]
          simp [boundary _ ce touching]
        · simp at hit; simp [hit]
    rw [eq]; exact (G.even_iff_degree _).mp ef _
  · have le : G.degree (fun e => C e && f e) v≤G.degree C v := by
      unfold degree; apply nsum_mono; intro e _; cases h : C e <;> cases k : f e <;> simp [h,k]
    have zero : G.degree C v=0 := by change ¬decide (0<G.degree C v)=true at on; simp at on; omega
    omega

/-- Two lifts with the same boundary bits on a circuit agree there up to a
    flip of the whole circuit. In particular a six-circuit retains the parity
    of the original lift. -/
theorem unchanged_six_parity {G : Graph} {C : G.Mask} (circ : G.Circuit C) (six : G.size C=6)
    (f g : G.Mask) (ef : G.Even f) (eg : G.Even g)
    (boundary : ∀ e, C e=false → (G.verticesOf C (G.tail e) || G.verticesOf C (G.head e))=true → f e=g e)
    (even : usedOn C f%2=0) : usedOn C g%2=0 := by
  let diff := fun e => C e && (f e ^^ g e)
  have parity : G.Even diff := restrict_to_circuit _ (even_xor ef eg) (by intro e off hit; rw [boundary e off hit]; simp)
  have sub : Submask diff C := fun _ h => ((Bool.and_eq_true _ _).mp h).1
  by_cases positive : 0<G.size diff
  · have same := circuit_minimal circ sub parity positive
    have sum : usedOn C f+usedOn C g=G.size C := by
      unfold usedOn size; simp only [← nsum_bool,← nsum_add]
      apply nsum_congr; intro e _
      have h := congrFun same e; change (C e && (f e ^^ g e))=C e at h
      cases a : C e <;> cases b : f e <;> cases c : g e <;> simp_all
    omega
  · have off (e : G.Edge) : diff e=false := by
      cases h : diff e with
      | false => rfl
      | true => exact False.elim (positive ((G.size_positive_iff _).mpr ⟨_,h⟩))
    have same : (fun e => C e && f e)=(fun e => C e && g e) := by
      funext e; have h := off e; change (C e && (f e ^^ g e))=false at h
      cases a : C e <;> cases b : f e <;> cases c : g e <;> simp_all
    change G.size _%2=0; rw [← same]; exact even

theorem original_six_bit {G : Graph} (C : G.Mask) (q : G.Flow) (i : Fin 6)
    (parity : ∀ a : Color, a≠(false,false) → classCount C q a%2=zeros C q%2) : usedOn C (palette q i).snd%2=0 := by
  have pattern (j : Fin 6) : ∃ a b : Color, a≠(false,false) ∧ b≠(false,false) ∧
      ∀ u v : Bool, (shuffle j (u,v)).2.toNat=(decide ((u,v)=a)).toNat+(decide ((u,v)=b)).toNat := by
    obtain ⟨j,h⟩ := j
    match j with
    | 0 => exact ⟨redColor,blueColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | 1 => exact ⟨redColor,greenColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | 2 => exact ⟨greenColor,blueColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | 3 => exact ⟨redColor,greenColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | 4 => exact ⟨greenColor,blueColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | 5 => exact ⟨redColor,blueColor,by decide,by decide,by intro u v; cases u <;> cases v <;> rfl⟩
    | n+6 => omega
  obtain ⟨a,b,ha,hb,pat⟩ := pattern i
  have sum : usedOn C (palette q i).snd=classCount C q a+classCount C q b := by
    unfold usedOn classCount size; simp only [← nsum_bool,← nsum_add]
    apply nsum_congr; intro e _
    have bit := congrArg Prod.snd (palette_label q e i)
    change (palette q i).snd e=_ at bit
    cases ce : C e with
    | false => simp
    | true =>
      have h := pat (q.fst e) (q.snd e)
      by_cases ea : (q.fst e,q.snd e)=a <;> by_cases eb : (q.fst e,q.snd e)=b <;>
        simpa [ce,bit,label,ea,eb] using h
  have a0 := parity a ha; have b0 := parity b hb; omega

end ShortestCycleCover.Graph
