import ShortestCycleCover.MinimumDegreeBound
import ShortestCycleCover.ForestReserves

namespace ShortestCycleCover.Graph

noncomputable def componentCount (G : Graph) := (G.representatives (fun _ => true)).length

theorem component_forest {G : Graph} (F : G.Mask) (R : (G.collapse F).Mask) (forest : (G.collapse F).Forest R) :
    (G.collapse F).size R+G.componentCount≤(G.representatives F).length := by
  obtain ⟨z,count⟩ := factor_quotient_with_order G (fun _ => true)
  have constant (v : G.Vertex) : z.atVertex (G.representative F v)=z.atVertex v := by
    let S := fun w => decide (z.atVertex w=z.atVertex v)
    have closed (e : G.Edge) (_ : F e=true) : G.cut S e=false := by simp [S,cut,z.same e rfl]
    have h := G.representative_closed F v S closed; simpa [S] using h
  have filled (i : Fin z.n) : ∃ v, G.activeRep F v=true ∧ z.atVertex v=i := by
    obtain ⟨v,hv⟩ := z.onto i
    exact ⟨G.representative F v,decide_eq_true (G.representative_idem _ _),(constant v).trans hv⟩
  have done := forest_partition (G.collapse F) R forest (G.activeRep F) z.n z.atVertex filled (by
    intro e _
    exact ⟨decide_eq_true (G.representative_idem F _),decide_eq_true (G.representative_idem F _),
      (constant _).trans ((z.same e rfl).trans (constant _).symm)⟩)
  rw [count] at done; exact done

theorem ear_component_cost (sz : SongZhuUnit) (ja : Jaeger) (G : Graph) (F : G.Mask)
    (ef : G.Even F) (odd : G.OddFiveAfter F) (C : G.Cover) (short : IsShortest C) :
    6*C.length+5*G.size F+3*G.componentCount≤11*G.m+3*G.n := by
  obtain ⟨es,s,h,budget⟩ := G.ear_decomposition F ef
  let U := earUnion (G:=G) es
  let Q := G.collapse U
  have even : G.Even U := by change G.Even (earUnion es); rw [h]; exact ef
  have valid : G.OddFiveAfter U := by change G.OddFiveAfter (earUnion es); rw [h]; exact odd
  obtain ⟨A,hA⟩ := s.first_cover sz ja even valid
  obtain ⟨pre,full⟩ := ja.flow Q (G.collapse_odd_five _ valid)
  obtain ⟨t,pruned,acyclic⟩ := Q.prune pre
  obtain ⟨B,hB⟩ := s.second_cover even t (fun e _ => pruned_full _ _ full pruned e)
  have forest (a : Color) (ne : a≠blueColor) :
      G.size (fun e => !U e && colorEdges t a e)+G.componentCount≤(G.representatives U).length := by
    have r := component_forest U _ (acyclic a ne)
    have le : G.size (fun e => !U e && colorEdges t a e) ≤ Q.size (colorEdges t a) :=
      size_mono (G:=G) (fun _ he => ((Bool.and_eq_true _ _).mp he).2)
    exact Nat.le_trans (Nat.add_le_add_right le _) r
  let k := (G.representatives F).length
  have eqk : (G.representatives U).length=k := congrArg (fun M => (G.representatives M).length) h
  have red := forest redColor (by decide); have green := forest greenColor (by decide)
  rw [eqk] at red green
  let ls := es.map G.size
  have cost : G.earCost es=(ls.map (· - 1)).sum := by simp [earCost,ls,nsum,List.map_map,Function.comp_def]
  have length : G.size F=ls.sum := h ▸ s.total_length
  have pos : ∀ l ∈ ls, 1 ≤ l := s.positive
  have ec := Ear.ear_count ls pos; have rs := Ear.sum_residues ls pos; have rd := Ear.rounding ls pos
  have aa : A.length+ls.sum ≤ 2*G.m+2*(ls.map (fun l => (l-1)/4)).sum := by simpa [ls,List.map_map,Function.comp_def] using hA
  have bb : B.length+3*G.componentCount ≤ G.m+3*k+(ls.map (· / 2)).sum := by
    have eq : (es.map (fun C => G.size C/2)).sum=(ls.map (·/2)).sum := by simp [ls,List.map_map,Function.comp_def]
    change B.length ≤ G.m+2*G.size (fun e => !U e && colorEdges t redColor e)+G.size (fun e => !U e && colorEdges t greenColor e)+_ at hB
    omega
  have ac := short A; have bc := short B
  change k+G.earCost es ≤ G.n at budget; omega

theorem component_ear_row (ed : Edmonds) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (minDeg : ∀ v,3≤G.wholeDegree v) (C : G.Cover) (short : IsShortest C) :
    (C.length:Rat)≤29*(G.m:Rat)/18-(2*(G.m:Rat)-3*(G.n:Rat))/6-(G.componentCount:Rat)/2 := by
  obtain ⟨H,D,factor,valid,_,mean⟩ := spanning_factors ed G br minDeg
  have each (M : H.Mask) (hm : M ∈ D.outcomes) :
      6*(C.length:Rat)+3*(G.componentCount:Rat)+5*(G.size (factor M):Rat)≤11*(G.m:Rat)+3*(G.n:Rat) := by
    obtain ⟨even,odd,_⟩ := valid M hm
    have h := ear_component_cost sz ja G _ even odd C short
    have cast : 6*(C.length:Rat)+5*(G.size (factor M):Rat)+3*(G.componentCount:Rat)≤11*(G.m:Rat)+3*(G.n:Rat) := by exact_mod_cast h
    grind
  have avg := D.mono each
  simp only [Distribution.add,Distribution.scale,Distribution.const,mean] at avg
  grind

/-- The component count is computed from the actual graph; the caller need
    not supply its summands. This includes the empty multigraph. -/
theorem minimum_degree_components (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (minDeg : ∀ v,3≤G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧
      (C.length:Rat)≤(2347/1467)*(G.m:Rat)-(59/163)*(G.componentCount:Rat) := by
  by_cases pos : 1≤G.m
  · obtain ⟨C,shortest,second,_⟩ := minimum_degree_bound ed fig sz ja G br pos minDeg
    have first := component_ear_row ed sz ja G br minDeg C shortest
    exact ⟨C,shortest,by grind⟩
  · have m : G.m=0 := by omega
    have count := nsum_mono (xs:=G.vertices) (f:=fun _ => 3) (g:=G.wholeDegree) (fun v _ => minDeg v)
    rw [nsum_const,List.length_finRange,G.whole_handshake,m] at count
    have n : G.n=0 := by omega
    have comp : G.componentCount=0 := by
      have h := List.length_filter_le (G.activeRep (fun _ => true)) G.vertices
      change G.componentCount≤G.vertices.length at h; simpa [vertices,n] using h
    have even : G.Even (fun _ => true) := by intro v; have := v.isLt; omega
    obtain ⟨C,eq,shortest⟩ := even_graph_length G even
    exact ⟨C,shortest,by rw [eq,m,comp]; grind⟩

end ShortestCycleCover.Graph
