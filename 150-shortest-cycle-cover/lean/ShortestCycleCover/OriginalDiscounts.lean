import ShortestCycleCover.FactorLifts
import ShortestCycleCover.ConnectedCubic

namespace ShortestCycleCover.Graph

def nodeSet {Q : Graph} (vs : List Q.Vertex) (v : Q.Vertex) := decide (v ∈ vs)

theorem shuffle_injective (j : Fin 6) (a b : Color) (eq : shuffle j a=shuffle j b) : a=b := by
  have check : ∀ j : Fin 6, ∀ a b c d : Bool, shuffle j (a,b)=shuffle j (c,d) → (a,b)=(c,d) := by decide
  exact check j a.1 a.2 b.1 b.2 eq

theorem shuffle_nonzero (j : Fin 6) (a : Color) (ne : a≠(false,false)) : shuffle j a≠(false,false) := by
  have zero : ∀ j : Fin 6, shuffle j (false,false)=(false,false) := by decide
  exact fun h => ne (shuffle_injective _ _ _ (h.trans (zero j).symm))

theorem shuffle_preimage (j : Fin 6) (a : Color) (ne : a≠(false,false)) : ∃ b : Color, b≠(false,false) ∧ shuffle j b=a := by
  have find : ∀ j : Fin 6, ∀ x y : Bool, (x,y)≠(false,false) →
      (shuffle j redColor=(x,y) ∨ shuffle j greenColor=(x,y) ∨ shuffle j blueColor=(x,y)) := by decide
  rcases find j a.1 a.2 ne with r|g|b
  · exact ⟨redColor,by decide,r⟩
  · exact ⟨greenColor,by decide,g⟩
  · exact ⟨blueColor,by decide,b⟩

def paintInterior {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) (j : Fin 6) : z.graph.Flow := by
  let p := palette q j
  have replace (a : H.Mask) (ea : H.Even a) (b : Bool) : z.graph.Even (fun e => if F e then b else a e) := by
    intro v
    have eq (e : H.Edge) : ((if F e then b else a e) && z.graph.endParity v e)=(a e && z.graph.endParity v e) := by
      cases h : F e with
      | false => rfl
      | true => simp [endParity,cut,FactorQuotient.graph,z.same e h]
    simp only [eq]; exact z.project a ea v
  exact ⟨fun e => if F e then false else p.fst e,fun e => if F e then true else p.snd e,
    replace _ p.fst_even false,replace _ p.snd_even true⟩

theorem paint_label {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) (j : Fin 6) (e : H.Edge) :
    label (paintInterior z q j) e=if F e then blueColor else shuffle j (label q e) := by
  cases h : F e with
  | false => simpa [label,paintInterior,h] using palette_label q e j
  | true => simp [label,paintInterior,h,blueColor]

theorem paint_full {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow)
    (ext : ∀ e,F e=false → q.support e=true) (j : Fin 6) (e : H.Edge) : (paintInterior z q j).support e=true := by
  have eq := paint_label z q j e
  have ne : label (paintInterior z q j) e≠(false,false) := by
    rw [eq]; split
    · decide
    next off =>
      apply shuffle_nonzero
      have nz := ext e (by simpa using off)
      unfold Flow.support at nz; intro h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h; simp_all [label]
  cases a : (paintInterior z q j).fst e <;> cases b : (paintInterior z q j).snd e <;> simp_all [label,Flow.support]

/-- These are exactly the two sources of an unmodified Lemma 17 discount:
    missing colors on the boundary of a singleton or pair, and Property 4b on
    a six-circuit with all colors present. No dummy edges occur in the data. -/
inductive OriginalDiscount {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) where
  | missing (vs : List (Fin z.n)) (nonempty : ∃ v,v ∈ vs) (colors : List Color)
      (distinct : colors.Nodup) (valid : ∀ a ∈ colors,a≠(false,false)) (cap : colors.length≤2)
      (absent : ∀ a ∈ colors, ∀ e, z.graph.cut (nodeSet (Q:=z.graph) vs) e=true → label q e≠a)
  | six (v : Fin z.n) (length : H.size (z.part v)=6)
      (degree : ∀ a : Color, a≠(false,false) → z.graph.degree (fun e => !F e && decide (label q e=a)) v≤2)
      (parity : ∀ a : Color,a≠(false,false) → classCount (z.part v) q a%2=zeros (z.part v) q%2)

namespace OriginalDiscount

def vertices {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} : OriginalDiscount z q → List (Fin z.n)
  | .missing vs .. => vs
  | .six v .. => [v]

def value {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} : OriginalDiscount z q → Nat
  | .missing _ _ cs .. => cs.length
  | .six .. => 1

theorem small {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} (g : OriginalDiscount z q) : g.value≤2 := by
  cases g with
  | missing _ _ _ _ _ cap _ => exact cap
  | six => exact (by decide : 1≤2)

theorem populated {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} (g : OriginalDiscount z q) : ∃ v,v ∈ g.vertices := by
  cases g with
  | missing _ h _ _ _ _ _ => exact h
  | six v _ _ _ => exact ⟨v,by simp [vertices]⟩

def credit {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} (j : Fin 6) : OriginalDiscount z q → Nat
  | .missing _ _ cs .. => nsum cs (fun a => 2*(decide (shuffle j a=redColor)).toNat+(decide (shuffle j a=greenColor)).toNat)
  | .six .. => 1

theorem mean_credit {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} (g : OriginalDiscount z q) :
    nsum (List.finRange 6) (fun j => g.credit j)=6*g.value := by
  cases g with
  | six => simp [credit,value,nsum_const]
  | missing vs non cs nd live cap absent =>
    simp only [credit,value,nsum_swap (List.finRange 6) cs]
    have one (a : Color) (h : a ∈ cs) : nsum (List.finRange 6) (fun j =>
        2*(decide (shuffle j a=redColor)).toNat+(decide (shuffle j a=greenColor)).toNat)=6 := by
      have ne := live a h
      exact palette_reserve a.1 a.2 (by obtain ⟨b,c⟩ := a; cases b <;> cases c <;> simp_all)
    rw [nsum_congr cs one,nsum_const]

end OriginalDiscount

/-- The original figure compares A's unmodified zero ceiling and B's
    baseline minus its published discounts. The only graphs and flows
    mentioned here are the original cubic graph and its factor quotient. -/
structure LukotkaFigure where
  table : ∀ (H : Graph) (F : H.Mask) (ef : H.Even F), H.Cubic → H.Bridgeless →
    (∀ v,H.degree F v=2) → H.OddFiveAfter F → ∀ (z : FactorQuotient H F) (ns : List H.Mask),
    ns.Nodup → (∀ P, P ∈ ns ↔ H.IsFactorPentagon F P) →
    ∃ (q : GoodFlowData H F) (gs : List (OriginalDiscount z q.q)),
      gs.Pairwise (fun a b => ∀ v ∈ a.vertices, v ∉ b.vertices) ∧
      (∀ g ∈ gs, ∀ v ∈ g.vertices, ¬H.IsolatedPentagon (z.part v)) ∧
      let A := coverA F ef q.q q.exterior
      let AMax := A.length+2*(ns.filter (fun P => decide (zeros P q.q=0))).length
      let BBase := H.m+nsum (List.finRange z.n) (fun v => H.size (z.part v)/2)+3*z.n
      3*AMax+6*BBase≤14*H.m+6*ns.length+6*nsum gs OriginalDiscount.value

end ShortestCycleCover.Graph
