import ShortestCycleCover.ReserveCounts
import ShortestCycleCover.ExpansionCore
import ShortestCycleCover.Subdivision

namespace ShortestCycleCover.Graph

theorem zero_closes_node {Q : Graph} (R : Q.Mask) (v : Q.Vertex) (zero : Q.degree R v=0) :
    Q.closedGroup R (nodeSet (Q:=Q) [v]) := by
  intro e he; have pos := Q.degree_hits_end he
  have t : Q.tail e≠v := by grind
  have h : Q.head e≠v := by grind
  simp [cut,nodeSet,t,h]

structure Retained {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow} (T : H.Mask)
    (j : Fin 6) (t : (z.graph.collapse T).Flow) (W : H.Mask) (g : OriginalDiscount z q) where
  red : Bool
  green : Bool
  bit : Bool
  redSlot : red=true → z.graph.untouchedGroup T g.vertices=true ∧
    (z.graph.collapse T).closedGroup (colorEdges t redColor) (nodeSet (Q:=z.graph) g.vertices)
  greenSlot : green=true → z.graph.untouchedGroup T g.vertices=true ∧
    (z.graph.collapse T).closedGroup (colorEdges t greenColor) (nodeSet (Q:=z.graph) g.vertices)
  bitSlot : bit=true → ∃ v, g.vertices=[v] ∧ usedOn (z.part v) W+1≤H.size (z.part v)/2
  pays : (if z.graph.untouchedGroup T g.vertices then g.credit j else 0)≤2*red.toNat+green.toNat+bit.toNat

theorem retain_group {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (D T : H.Mask) (q : H.Flow) (ext : ∀ e,F e=false → q.support e=true) (j : Fin 6)
    (t : (z.graph.collapse T).Flow) (pruned : PrunedFrom (projectFlow (G:=z.graph) T (paintInterior z q j)) t)
    (lift : MergedLift z D T t) (g : OriginalDiscount z q) : Nonempty (Retained T j t lift.bit g) := by
  by_cases clean : z.graph.untouchedGroup T g.vertices=true
  · cases g with
    | missing vs non cs nd live cap absent =>
      let r := missingFlag cs j redColor
      let g := missingFlag cs j greenColor
      refine ⟨⟨r,g,false,fun h => ⟨clean,missing_closed z T q j t pruned vs clean cs absent _ (by decide) h⟩,
        fun h => ⟨clean,missing_closed z T q j t pruned vs clean cs absent _ (by decide) h⟩,by simp,?_⟩⟩
      rw [ite_eq_left clean]
      change nsum cs _≤2*r.toNat+g.toNat+0
      rw [nsum_add,nsum_scale,← missing_count cs nd j redColor,← missing_count cs nd j greenColor]
      exact Nat.le_refl _
    | six v len two parity =>
      have hz := clean_vertex clean (show v ∈ [v] by simp)
      rcases six_keep_or_reserve z reg D T q ext j t pruned lift v hz len two parity with red|green|bit
      · exact ⟨⟨true,false,false,fun _ => ⟨clean,zero_closes_node _ _ red⟩,by simp,by simp,by simp [clean,OriginalDiscount.credit]⟩⟩
      · exact ⟨⟨false,true,false,by simp,fun _ => ⟨clean,zero_closes_node _ _ green⟩,by simp,by simp [clean,OriginalDiscount.credit]⟩⟩
      · exact ⟨⟨false,false,true,by simp,by simp,fun _ => ⟨v,rfl,bit⟩,by simp [clean,OriginalDiscount.credit]⟩⟩
  · exact ⟨⟨false,false,false,by simp,by simp,by simp,by simp [clean]⟩⟩

theorem projected_palette_bonus {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (D T : H.Mask) (mark : Submask T D) (q : H.Flow) (ext : ∀ e,F e=false → q.support e=true)
    (gs : List (OriginalDiscount z q)) (apart : gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices)) (j : Fin 6)
    (bonus : Bool) (unused : bonus=true → ∃ v, z.graph.activeRep T v=true ∧ ∀ g ∈ gs,v ∉ g.vertices) :
    ∃ B : (H.core D).Cover, (∀ i, let e := (H.realEdges D).get i
      B.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (shuffle j (label q e))) ∧
      B.length+nsum (gs.filter (fun g => z.graph.untouchedGroup T g.vertices))
        (OriginalDiscount.credit j)+3*bonus.toNat ≤
      (H.core D).m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*(z.graph.representatives T).length := by
  let Q := z.graph.collapse T
  let start := projectFlow (G:=z.graph) T (paintInterior z q j)
  obtain ⟨t,pruned,forests⟩ := Q.prune start
  have full (e : Q.Edge) : t.support e=true := by
    rcases pruned e with eq|blue
    · exact (congrArg (fun c : Color => c.1 || c.2) eq).trans (paint_full z q ext j e)
    · exact congrArg (fun c : Color => c.1 || c.2) blue
  have ef := (H.even_iff_degree F).mpr (by simp [reg])
  obtain ⟨lift⟩ := z.merged_lift ef D T mark t full
  let plan := fun g => Classical.choice (retain_group z reg D T q ext j t pruned lift g)
  let active := z.graph.activeRep T
  have live (v : Fin z.n) (zero : z.graph.degree T v=0) : active v=true :=
    decide_eq_true ((untouched_rep (G:=z.graph) T v zero v).mpr rfl)
  have ends (R : Q.Mask) (e : Q.Edge) (_ : R e=true) : active (Q.tail e)=true ∧ active (Q.head e)=true :=
    ⟨decide_eq_true (z.graph.representative_idem T _),decide_eq_true (z.graph.representative_idem T _)⟩
  have reserve (a : Color) (ne : a≠blueColor) (flag : OriginalDiscount z q → Bool)
      (slot : ∀ g, flag g=true → z.graph.untouchedGroup T g.vertices=true ∧ Q.closedGroup (colorEdges t a) (nodeSet (Q:=Q) g.vertices)) :
      Q.size (colorEdges t a)+(gs.filter flag).length+bonus.toNat≤(z.graph.representatives T).length := by
    apply forest_charges_bonus _ (forests _ ne) active (ends _) gs OriginalDiscount.vertices flag apart _ bonus unused
    intro g _ h; obtain ⟨clean,closed⟩ := slot g h
    exact ⟨g.populated,fun v hv => live v (clean_vertex clean hv),closed⟩
  let rs := fun g => (plan g).red
  let gr := fun g => (plan g).green
  let bits := fun g => (plan g).bit
  have red := reserve redColor (by decide) rs (fun g => (plan g).redSlot)
  have green := reserve greenColor (by decide) gr (fun g => (plan g).greenSlot)
  have bit := singleton_savings gs OriginalDiscount.vertices apart bits (fun i => usedOn (z.part i) lift.bit)
    (fun i => H.size (z.part i)/2) (fun i => by have := lift.short i; omega) (fun g _ => (plan g).bitSlot)
  have charge := nsum_mono (xs:=gs) (fun g _ => (plan g).pays)
  change nsum gs (fun g => if z.graph.untouchedGroup T g.vertices then g.credit j else 0)≤
    nsum gs (fun g => 2*(rs g).toNat+(gr g).toNat+(bits g).toNat) at charge
  rw [← sum_filter,nsum_add,nsum_add,nsum_scale,nsum_bool,nsum_bool,nsum_bool] at charge
  have length := lift.account
  change lift.cover.length ≤ (H.core D).m+2*Q.size (colorEdges t redColor)+Q.size (colorEdges t greenColor)+_ at length
  refine ⟨lift.cover,?_,by omega⟩
  intro i
  let e := (H.realEdges D).get i
  have bound := lift.multiplicities i
  change lift.cover.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (label t e) at bound
  change lift.cover.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (shuffle j (label q e))
  cases h : F e with
  | true => simpa [h] using bound
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte] at bound ⊢
    apply Nat.le_trans bound
    rcases pruned e with eq|blue
    · change label t e=label (paintInterior z q j) e at eq
      rw [eq,paint_label,h]; exact Nat.le_refl _
    · have low : ∀ k : Fin 6, ∀ x y : Bool, (x || y)=true →
            exteriorMultiplicity blueColor ≤ exteriorMultiplicity (shuffle k (x,y)) := by decide
      rw [blue]; exact low j _ _ (ext e h)

theorem projected_palette {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (D T : H.Mask) (mark : Submask T D) (q : H.Flow) (ext : ∀ e,F e=false → q.support e=true)
    (gs : List (OriginalDiscount z q)) (apart : gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices)) (j : Fin 6) :
    ∃ B : (H.core D).Cover, (∀ i, let e := (H.realEdges D).get i
      B.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (shuffle j (label q e))) ∧
      B.length+nsum (gs.filter (fun g => z.graph.untouchedGroup T g.vertices))
        (OriginalDiscount.credit j) ≤
      (H.core D).m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*(z.graph.representatives T).length := by
  simpa only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using
    projected_palette_bonus z reg D T mark q ext gs apart j false (by simp)

theorem core_size_partition (H : Graph) (D : H.Mask) : (H.core D).m+H.size D=H.m := by
  change (H.edges.filter (fun e => !D e)).length+(H.edges.filter D).length=_
  simp only [← nsum_bool,← nsum_add]
  have eq (e : H.Edge) : (!D e).toNat+(D e).toNat=1 := by cases D e <;> rfl
  simp [eq,nsum_const,edges]

theorem projected_B {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (D T : H.Mask) (mark : Submask T D) (q : H.Flow) (ext : ∀ e,F e=false → q.support e=true)
    (gs : List (OriginalDiscount z q)) (apart : gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices))
    (sel : Fin z.n → Bool) (empty : ∀ g ∈ gs,∀ v ∈ g.vertices,sel v=false)
    (proper : ∀ e,T e=true → z.graph.tail e≠z.graph.head e)
    (owner : ∀ e,T e=true → sel (z.graph.tail e)=true ∨ sel (z.graph.head e)=true)
    (degree : ∀ v,sel v=true → z.graph.degree T v≤5)
    (extra : List (H.core D).Edge) (L : Nat) (minimal : ∀ C : (H.core D).Cover,L≤C.length+nsum extra C.multiplicity) :
    5*L+5*H.size D+H.size T+5*nsum gs OriginalDiscount.value≤
      5*(H.m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*z.n)+10*extra.length := by
  let clean := fun g : OriginalDiscount z q => z.graph.untouchedGroup T g.vertices
  let kept := gs.filter clean; let lost := gs.filter (fun g => !clean g)
  let cap := nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)
  let count := (z.graph.representatives T).length
  let allowance := fun (j : Fin 6) (i : (H.core D).Edge) =>
    let e := (H.realEdges D).get i
    if F e then 2 else exteriorMultiplicity (shuffle j (label q e))
  have edgeMean (i) : nsum (List.finRange 6) (fun j => allowance j i)=12 := by
    let e := (H.realEdges D).get i
    change nsum (List.finRange 6) (fun j => if F e then 2 else exteriorMultiplicity (shuffle j (label q e)))=12
    cases h : F e with
    | true => simp only [↓reduceIte,nsum_const,List.length_finRange]
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact matching_palette_cost (q.fst e) (q.snd e) (ext e h)
  have each (j : Fin 6) : L+nsum kept (OriginalDiscount.credit j)≤(H.core D).m+cap+3*count+nsum extra (allowance j) := by
    obtain ⟨C,edges,cost⟩ := projected_palette z reg D T mark q ext gs apart j
    have copies : nsum extra C.multiplicity≤nsum extra (allowance j) := nsum_mono (fun i _ => edges i)
    have h := minimal C
    change C.length+nsum kept _≤(H.core D).m+cap+3*count at cost
    omega
  have budget := nsum_mono (xs:=List.finRange 6) (fun j _ => each j)
  simp only [nsum_add,nsum_const,nsum_swap (List.finRange 6) kept,nsum_swap (List.finRange 6) extra,
    OriginalDiscount.mean_credit,edgeMean,nsum_scale,List.length_finRange] at budget
  have loss := lost_credits gs apart T sel empty
  have rank := marked_rank_and_touched (Q:=z.graph) T sel proper owner degree
  have order := roots_rank (Q:=z.graph) T sel
  have all : nsum kept OriginalDiscount.value+nsum lost OriginalDiscount.value=nsum gs OriginalDiscount.value := by
    unfold kept lost; rw [sum_filter,sum_filter,← nsum_add]
    apply nsum_congr; intro g _; cases clean g <;> simp
  change nsum lost _≤_ at loss
  change z.graph.size T≤5*(z.n-count) ∧ _≤z.n-count at rank
  change _+count=z.n at order
  have sz := core_size_partition H D
  have firstRank : H.size T≤5*(z.n-count) := rank.1
  have secondRank := rank.2
  have algebra (length realEdges d m remaining allCredits losses allowance vertices k rank marked copies : Nat)
      (cost : length*6+6*remaining≤(realEdges+allowance+3*k)*6+12*copies)
      (partition : realEdges+d=m) (split : remaining+losses=allCredits)
      (saved : losses≤2*rank) (rankEq : rank+k=vertices) (marks : marked≤5*rank) :
      5*length+5*d+marked+5*allCredits≤5*(m+allowance+3*vertices)+10*copies := by omega
  exact algebra L (H.core D).m (H.size D) H.m _ _ _ cap z.n count (z.n-count) (H.size T) extra.length
    (by simpa only [Nat.add_mul] using budget) sz all (Nat.le_trans loss (Nat.mul_le_mul_left 2 secondRank)) (by omega) firstRank

end ShortestCycleCover.Graph
