import ShortestCycleCover.Palette
import ShortestCycleCover.ThreadGeometry

namespace ShortestCycleCover.Graph

/-- Only the representatives of factor components and the omitted degree-two
    vertices are active in the quotient. A surviving edge at an omitted vertex
    lies on the same thread as its representative edge. -/
structure QuotientVertices (Q : Graph) where
  active : Q.Vertex → Bool
  omitted : Q.Vertex → Bool
  inside : ∀ v, omitted v=true → active v=true
  root : Q.Vertex
  rootActive : active root=true
  rootKept : omitted root=false
  ends : ∀ e, Q.tail e≠Q.head e → active (Q.tail e)=true ∧ active (Q.head e)=true
  representativeEdge : Q.Vertex → Q.Edge
  thread : ∀ v, omitted v=true → ∀ e, Q.endParity v e=true → Q.AlongThread e (representativeEdge v)

def QuotientVertices.absent {Q : Graph} (t : QuotientVertices Q) (q : Q.Flow) (a : Color) (v : Q.Vertex) :=
  t.omitted v && decide (label q (t.representativeEdge v) ≠ a)

theorem QuotientVertices.color_bound {Q : Graph} (t : QuotientVertices Q) (q g : Q.Flow)
    (pruned : PrunedFrom q g) (a : Color) (nonblue : a≠blueColor) (forest : Q.Forest (colorEdges g a)) :
    Q.size (colorEdges g a)+(Q.vertices.filter (t.absent q a)).length+1 ≤ (Q.vertices.filter t.active).length := by
  let remaining := fun v => t.active v && !(t.absent q a v)
  have root : remaining t.root=true := by simp [remaining,absent,t.rootActive,t.rootKept]
  have allowed (e : Q.Edge) (he : colorEdges g a e=true) : remaining (Q.tail e)=true ∧ remaining (Q.head e)=true := by
    have nonloop := forest_nonloop forest _ he
    have ends := t.ends e nonloop
    have edge : label g e=a := of_decide_eq_true he
    have old : label q e=a := by rcases pruned e with eq|eq <;> grind
    have ok (v : Q.Vertex) (hv : t.active v=true) (hit : Q.endParity v e=true) : remaining v=true := by
      cases h : t.omitted v with
      | false => simp [remaining,absent,h,hv]
      | true =>
        have same := alongThread_label q (t.thread v h e hit)
        simp [remaining,absent,h,hv,← same,old]
    exact ⟨ok _ ends.1 (by simp [endParity,cut,Ne.symm nonloop]),ok _ ends.2 (by simp [endParity,cut,nonloop])⟩
  have bound := forest_size Q _ forest remaining ⟨_,root⟩ allowed
  have partition : (Q.vertices.filter remaining).length+(Q.vertices.filter (t.absent q a)).length=(Q.vertices.filter t.active).length := by
    simp only [← nsum_bool, ← nsum_add]
    apply nsum_congr; intro v _
    have h := t.inside v
    cases act : t.active v <;> cases omittedAt : t.omitted v <;> cases hit : decide (label q (t.representativeEdge v)≠a) <;>
      simp_all [remaining,absent]
  omega

theorem palette_full {G : Graph} (q : G.Flow) (full : ∀ e, q.support e=true)
    (i : Fin 6) (e : G.Edge) : (palette q i).support e=true := by
  have nz : ∀ (i : Fin 6) (x y : Bool), (x || y)=true →
      ((shuffle i (x,y)).1 || (shuffle i (x,y)).2)=true := by decide
  have h := nz i (q.fst e) (q.snd e) (full e)
  rw [← show label q e=(q.fst e,q.snd e) from rfl,← palette_label] at h
  exact h

theorem pruned_full {G : Graph} (q g : G.Flow) (full : ∀ e, q.support e=true)
    (pruned : PrunedFrom q g) (e : G.Edge) : g.support e=true := by
  change ((label g e).1 || (label g e).2)=true
  rcases pruned e with h|h <;> rw [h] <;> first | exact full e | rfl

theorem QuotientVertices.palette_absence {Q : Graph} (t : QuotientVertices Q) (q : Q.Flow)
    (full : ∀ e, q.support e=true) (a : Color) (nonzero : a≠(false,false)) :
    nsum (List.finRange 6) (fun i => (Q.vertices.filter (t.absent (palette q i) a)).length) =
    4*(Q.vertices.filter t.omitted).length := by
  simp only [← nsum_bool]
  rw [nsum_swap,← nsum_scale]
  apply nsum_congr; intro v _
  cases h : t.omitted v with
  | false => simp only [absent,h,Bool.false_and,Bool.toNat_false,Nat.mul_zero,nsum_const,Nat.zero_mul]
  | true =>
    have two := palette_counts q (t.representativeEdge v) (full _) a nonzero
    rw [← nsum_bool] at two
    let pred := fun i => label (palette q i) (t.representativeEdge v)=a
    have both : nsum (List.finRange 6) (fun i => (decide (pred i)).toNat)+
        nsum (List.finRange 6) (fun i => (decide (¬pred i)).toNat)=6 := by
      rw [← nsum_add]
      have one (i : Fin 6) : (decide (pred i)).toNat+(decide (¬pred i)).toNat=1 := by by_cases h : pred i <;> simp [h]
      simp only [one,nsum_const,List.length_finRange]
    simp only [absent,h,Bool.true_and,Bool.toNat_true,Nat.mul_one]
    change nsum (List.finRange 6) (fun i => (decide (¬pred i)).toNat)=4
    change nsum (List.finRange 6) (fun i => (decide (pred i)).toNat)=2 at two
    omega

/-- The selected cover is bounded by the mean over the six palettes. -/
theorem EarSchedule.forest_cover (ja : Jaeger) {G : Graph} {ears : List G.Mask} (s : EarSchedule G ears)
    (ef : G.Even (earUnion ears)) (odd : G.OddFiveAfter (earUnion ears))
    (t : QuotientVertices (G.collapse (earUnion ears))) (k d : Nat)
    (activeCount : (G.vertices.filter t.active).length=k+d)
    (omittedCount : (G.vertices.filter t.omitted).length=d) :
    ∃ C : G.Cover, C.length+3 ≤ G.m+3*k+d+(ears.map (fun C => G.size C/2)).sum := by
  let F := earUnion ears
  let Q := G.collapse F
  obtain ⟨q,full⟩ := ja.flow Q (G.collapse_odd_five _ odd)
  let A := fun i => (Q.vertices.filter (t.absent (palette q i) redColor)).length
  let B := fun i => (Q.vertices.filter (t.absent (palette q i) greenColor)).length
  have pa := t.palette_absence q full redColor (by decide)
  have pb := t.palette_absence q full greenColor (by decide)
  change nsum (List.finRange 6) A=4*(G.vertices.filter t.omitted).length at pa
  change nsum (List.finRange 6) B=4*(G.vertices.filter t.omitted).length at pb
  rw [omittedCount] at pa pb
  have enough : ∃ i : Fin 6, 2*d ≤ 2*A i+B i := by
    by_cases some : ∃ i : Fin 6, 2*d ≤ 2*A i+B i
    · exact some
    · have h (i : Fin 6) : 2*A i+B i < 2*d := Nat.lt_of_not_ge (fun hh => some ⟨i,hh⟩)
      have hh := count_strict (xs:=List.finRange 6) (f:=fun i => 2*A i+B i) (g:=fun _ => 2*d)
        (fun i _ => Nat.le_of_lt (h i)) ⟨0,List.mem_finRange _,h _⟩
      rw [nsum_add,nsum_scale,pa,pb,nsum_const,List.length_finRange] at hh
      omega
  obtain ⟨i,hi⟩ := enough
  obtain ⟨g,pruned,acyclic⟩ := prune Q (palette q i)
  have rr := t.color_bound _ _ pruned redColor (by decide) (acyclic _ (by decide))
  have gg := t.color_bound _ _ pruned greenColor (by decide) (acyclic _ (by decide))
  obtain ⟨C,cost⟩ := s.second_cover ef g (fun e _ => pruned_full _ _ (palette_full q full i) pruned e)
  have subset (a : Color) : G.size (fun e => !F e && colorEdges g a e) ≤ Q.size (colorEdges g a) := by
    unfold size; simp only [← nsum_bool]
    apply nsum_mono; intro e _; cases F e <;> cases colorEdges g a e <;> decide
  have red := subset redColor; have green := subset greenColor
  change Q.size (colorEdges g redColor)+A i+1 ≤ (G.vertices.filter t.active).length at rr
  change Q.size (colorEdges g greenColor)+B i+1 ≤ (G.vertices.filter t.active).length at gg
  refine ⟨C,?_⟩; dsimp [F] at red green; omega

end ShortestCycleCover.Graph
