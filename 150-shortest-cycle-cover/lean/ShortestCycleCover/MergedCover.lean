import ShortestCycleCover.ProjectedCovers
import ShortestCycleCover.QuotientPalette

namespace ShortestCycleCover.Graph

/-- Cover B after the marked matching edges T have been contracted before
    pruning. The two lifts agree exactly with the quotient colors on real
    matching edges. Artificial matching edges are allowed to become zero. -/
theorem merged_cover (G : Graph) (D T : G.Mask) (ears : List G.Mask) (schedule : G.EarSchedule ears)
    (ef : G.Even (earUnion ears)) (marked : Submask T D)
    (q : ((G.collapse (earUnion ears)).collapse T).Flow)
    (full : ∀ e, q.support e=true) :
    ∃ B : (G.core D).Cover,
      B.length ≤ (G.core D).m + 2*G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q redColor) + G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q greenColor) +
        (ears.map (fun C => G.size C/2)).sum := by
  let F := earUnion ears
  let Q := G.collapse F
  obtain ⟨mid,hm⟩ := Q.lift_flow T q
  obtain ⟨g,hg⟩ := G.lift_flow F mid
  obtain ⟨W,evenW,hw,cheap⟩ := schedule.short_lift g.snd g.snd_even
  have real (e : G.Edge) (hd : D e=false) (hf : F e=false) :
      g.fst e=q.fst e ∧ W e=q.snd e := by
    have ht : T e=false := by have := marked e; cases h : T e <;> simp_all
    exact ⟨(hg e hf).1.trans (hm e ht).1,(hw e hf).trans ((hg e hf).2.trans (hm e ht).2)⟩
  let B : G.RealCover D := {
    a := g.fst
    b := fun e => g.fst e ^^ F e
    c := W
    evenA := g.fst_even
    evenB := even_xor g.fst_even ef
    evenC := evenW
    real := by
      intro e hd
      cases ff : F e with
      | true => cases g.fst e <;> rfl
      | false =>
        have ⟨a,b⟩ := real e hd ff
        have nz := full e
        simpa [a,b,Flow.support] using nz }
  have m : (G.core D).m=nsum G.edges (fun e => (!D e).toNat) := (nsum_bool ..).symm
  have account : B.project.length ≤ (G.core D).m + 2*G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q redColor) +
      G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q greenColor)+usedOn F W := by
    rw [RealCover.project_length,sum_filter,m]
    unfold usedOn size
    simp only [← nsum_bool,← nsum_scale,← nsum_add]
    apply nsum_mono; intro e _
    change (if !D e then (g.fst e).toNat+(g.fst e ^^ F e).toNat+(W e).toNat else 0) ≤ _
    cases hd : D e with
    | true => simp
    | false =>
      cases hf : F e with
      | true =>
        cases g.fst e <;> cases W e <;> simp <;> omega
      | false =>
        have ⟨x,y⟩ := real e hd hf
        have nz := full e
        simp only [Flow.support] at nz
        cases a : q.fst e <;> cases b : q.snd e <;>
          simp_all [colorEdges,label,redColor,greenColor]
  exact ⟨B.project,by change usedOn F W ≤ _ at cheap; omega⟩

end ShortestCycleCover.Graph
