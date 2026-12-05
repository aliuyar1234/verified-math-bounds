import ShortestCycleCover.MatchingProjection
import ShortestCycleCover.MinDegThree

namespace ShortestCycleCover.Graph

theorem weighted_selected (ps : List α) (pick : α → Bool) (x : α → Nat) :
    (nsum (ps.filter pick) x:Rat)=total ps (fun P => (x P:Rat)*indicator (pick P)) := by
  rw [total_filter,rat_nsum]

theorem selected_internal (ps : List α) (pick : α → Bool) (i : α → Nat) :
    (((ps.filter pick).filter (fun P => decide (0<i P))).length:Rat)=
      total ps (fun P => MinDeg.hasInternal (i P)*indicator (pick P)) := by
  rw [total_filter,← total_indicator]
  apply congrArg List.sum; apply List.map_congr_left; intro p _
  by_cases zero : i p=0 <;> simp [MinDeg.hasInternal,indicator,zero,Nat.pos_of_ne_zero]

theorem projection_average (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (H : Graph)
    (c : H.Cubic) (br : H.Bridgeless) (dummy : H.Mask) (forest : H.Forest dummy)
    (extra : List (H.core dummy).Edge) (L : Nat) (minimal : ∀ C : (H.core dummy).Cover,L≤C.length+nsum extra C.multiplicity) :
    (L:Rat)≤(212*(H.m:Rat)-153*(H.size dummy:Rat)+300*(extra.length:Rat))/135 := by
  obtain ⟨o⟩ := dummy_ownership dummy forest
  obtain ⟨ps,nd,family⟩ := H.isolated_family
  obtain ⟨dist,valid,marg⟩ := uniform_factors ed H c br
  let i := fun P => H.size (o.internal P)
  let x := fun P => H.size (o.leaves P)
  let dummies := H.edges.filter dummy
  let π := fun P => dist.mean (fun M => indicator (selects P M))
  have per (M : H.Mask) (mem : M ∈ dist.outcomes) :
      45*(L:Rat)+45*(H.size dummy:Rat)+15*total dummies (fun e => indicator (M e))+
        30*total ps (fun P => MinDeg.hasInternal (i P)*indicator (selects P M))+
        6*total ps (fun P => (x P:Rat)*indicator (selects P M))+
        15*total extra (fun i => indicator (M ((H.realEdges dummy).get i))) ≤
      70*(H.m:Rat)+30*total ps (fun P => indicator (selects P M))+105*(extra.length:Rat) := by
    have row := matching_projection fig sz H c br dummy forest o ps nd family M (valid M mem).1 (valid M mem).2 extra L minimal
    have dm : H.size (fun e => dummy e && M e)=(dummies.filter M).length := by simp [size,dummies,List.filter_filter,Bool.and_comm]
    rw [← selected_internal,← weighted_selected,total_indicator,total_indicator]
    rw [total_indicator,← nsum_bool extra]
    rw [dm] at row; exact_mod_cast row
  have mean := dist.mono per
  simp only [Distribution.add,Distribution.scale,Distribution.const,Distribution.sum,marg,total_const] at mean
  change 45*(L:Rat)+45*(H.size dummy:Rat)+15*((dummies.length:Rat)*(1/3))+
    30*total ps (fun P => MinDeg.hasInternal (i P)*π P)+6*total ps (fun P => (x P:Rat)*π P)+15*((extra.length:Rat)*(1/3)) ≤ 70*(H.m:Rat)+30*total ps π+105*(extra.length:Rat) at mean
  have low (P : H.Mask) : 0≤π P := by
    have h := dist.mono (f:=fun _ => 0) (g:=fun M => indicator (selects P M)) (by
      intro M _; cases selects P M <;> simp [indicator] <;> grind)
    simpa [π,dist.const] using h
  have localBound (P : H.Mask) (hp : P ∈ ps) :
      (1/45)*((i P:Rat)+(x P:Rat))≤1/9+(-2/3)*π P+(2/3)*(MinDeg.hasInternal (i P)*π P)+(2/15)*((x P:Rat)*π P) := by
    have iso := (family P).mp hp
    have endpoint := MinDeg.endpoint_saving (i P) (x P) (π P) (o.five iso.1) (low P) (uniform_selection c br iso.1 dist valid marg)
    grind
  have savings := total_mono localBound
  simp only [total_add,total_scale,total_const] at savings
  let u := H.n-5*ps.length
  have assigned := o.total c ps nd (fun P hp => (family P).mp hp)
  change H.size dummy≤u+nsum ps (fun P => i P+x P) at assigned
  have own : (H.size dummy:Rat)≤(u:Rat)+total ps (fun P => (i P:Rat)+(x P:Rat)) := by
    have nat : (H.size dummy:Rat)≤(u:Rat)+(nsum ps (fun P => i P+x P):Rat) := by exact_mod_cast assigned
    rw [rat_nsum] at nat; push_cast at nat; exact nat
  rw [total_add] at own
  have pack := pentagon_packing c ps nd (fun P hp => (family P).mp hp)
  have size : u+5*ps.length=H.n := by dsimp [u]; omega
  have rc : (u:Rat)+5*(ps.length:Rat)=(H.n:Rat) := by exact_mod_cast size
  have hc : 3*(H.n:Rat)=2*(H.m:Rat) := by exact_mod_cast cubic_order c
  have dd : dummies.length=H.size dummy := rfl
  rw [dd] at mean
  grind

/-- All bridgeless nonempty multigraphs of minimum degree at least three. -/
theorem minimum_degree_bound (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1≤G.m) (minDeg : ∀ v,3≤G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧
      (C.length:Rat) ≤ (212*(G.m:Rat)+59*(2*(G.m:Rat)-3*(G.n:Rat)))/135 ∧
      (C.length:Rat) ≤ (2347/1467)*(G.m:Rat)-59/163 := by
  obtain ⟨C,shortest,ear⟩ := minimum_degree_ear_bound ed ja sz G br pos minDeg
  obtain ⟨H,expand,c,bri⟩ := cubic_expansion G br minDeg
  let s := 2*G.m-3*G.n
  have emptyForest : G.Forest (fun _ => false) := by
    intro f sub _ i; cases h : f i with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (sub i h))
  obtain ⟨embed,D,inj,ev,forest,off,onto,size⟩ := expand.forest_embedding (fun _ => false) emptyForest
  have minCore (A : (H.core D).Cover) : C.length≤A.length := by
    obtain ⟨B,equal,_⟩ := core_cover_on_original embed inj ev D off onto A
    rw [← equal]; exact shortest B
  have row := projection_average ed fig sz H c bri D forest [] C.length (by simpa [nsum] using minCore)
  have count := nsum_mono (xs:=G.vertices) (f:=fun _ => 3) (g:=G.wholeDegree) (fun v _ => minDeg v)
  rw [nsum_const,List.length_finRange,G.whole_handshake] at count
  have ns : s+3*G.n=2*G.m := by dsimp [s]; omega
  have eqsize : G.size (fun _ => false)=0 := by unfold Graph.size; simp
  have sd : H.size D=s := by simpa [eqsize,s] using size
  have h : (H.m:Rat)=(G.m:Rat)+(s:Rat) := by exact_mod_cast expand.counts.1
  have eqs : (s:Rat)+3*(G.n:Rat)=2*(G.m:Rat) := by exact_mod_cast ns
  simp [sd] at row
  exact ⟨C,shortest,by grind,by grind⟩

end ShortestCycleCover.Graph
