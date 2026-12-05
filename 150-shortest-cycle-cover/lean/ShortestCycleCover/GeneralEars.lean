import ShortestCycleCover.EarRank
import ShortestCycleCover.FactorBounds

namespace ShortestCycleCover.Graph

theorem surviving_even {G : Graph} (R F : G.Mask) (ef : G.Even F) :
    (G.collapse R).Even (surviving F R) := by
  intro v
  have eq (e : G.Edge) : (surviving F R e && (G.collapse R).endParity v e) = (F e && (G.collapse R).endParity v e) := by
    cases h : R e with
    | false => simp [surviving,h]
    | true => simp [surviving,h,endParity,cut,G.representative_edge R e h]
  exact (congrArg (parity (G.collapse R).edges) (funext eq)).trans (G.project_even _ _ ef v)

def earCost (G : Graph) (ears : List G.Mask) := nsum ears (fun C => G.size C-1)

theorem complete_ears (G : Graph) (F : G.Mask) (ef : G.Even F) (ears : List G.Mask)
    (s : EarSchedule G ears) (within : Submask (earUnion ears) F)
    (budget : (G.representatives (earUnion ears)).length+G.earCost ears ≤ G.n) :
    ∃ es : List G.Mask, EarSchedule G es ∧ earUnion es=F ∧
      (G.representatives F).length+G.earCost es ≤ G.n := by
  let R := earUnion ears
  let rem := surviving F R
  by_cases positive : 0<G.size rem
  · have eqSize : (G.collapse R).size rem=G.size rem := rfl
    obtain ⟨C,part,circ⟩ := circuit_in_even (surviving_even R F ef) (eqSize ▸ positive)
    have apart (e : G.Edge) (he : C e=true) : R e=false := by
      have := (Bool.and_eq_true _ _).mp (part e he); simpa using this.2
    have inF (e : G.Edge) (he : C e=true) : F e=true := ((Bool.and_eq_true _ _).mp (part e he)).1
    let es : List G.Mask := C::ears
    have next : EarSchedule G es := .cons apart circ s
    have incl : Submask (earUnion (G:=G) es) F := by
      intro e he
      rcases (Bool.or_eq_true _ _).mp he with hc|hr
      · exact inF e hc
      · exact within e hr
    have gain := G.ear_rank_change R C circ
    have cash : (G.representatives (earUnion es)).length+G.earCost es ≤ G.n := by
      change (G.representatives (unionMask C R)).length+(G.size C-1+G.earCost ears) ≤ _
      change (G.representatives R).length+G.earCost ears ≤ G.n at budget
      omega
    have less : G.size (surviving F (earUnion (G:=G) es))<G.size rem := by
      unfold size; simp only [← nsum_bool]
      apply count_strict
      · intro e _; change (F e && !(C e || R e)).toNat ≤ (F e && !R e).toNat
        cases F e <;> cases R e <;> cases C e <;> decide
      · obtain ⟨e,he⟩ := (G.size_positive_iff C).mp circ.1
        exact ⟨e,List.mem_finRange _,by change (F e && !(C e || R e)).toNat < (F e && !R e).toNat; simp [he,apart _ he,inF _ he]⟩
    exact complete_ears G F ef es next incl cash
  · have all : R=F := by
      funext e
      have sub := within e
      have no : rem e=false := by
        cases h : rem e with
        | false => rfl
        | true => exact False.elim (positive ((G.size_positive_iff rem).mpr ⟨e,h⟩))
      change (F e && !R e)=false at no
      change R e=true → F e=true at sub
      cases r : R e <;> cases f : F e <;> simp_all
    exact ⟨ears,s,all,all ▸ budget⟩
termination_by G.size (surviving F (earUnion ears))
decreasing_by exact less

theorem ear_decomposition (G : Graph) (F : G.Mask) (ef : G.Even F) :
    ∃ ears : List G.Mask, EarSchedule G ears ∧ earUnion ears=F ∧
      (G.representatives F).length+G.earCost ears ≤ G.n := by
  apply complete_ears _ _ ef [] .nil (by intro e h; contradiction)
  change (G.vertices.filter _).length+0 ≤ G.n
  simpa only [Nat.add_zero,List.length_finRange] using List.length_filter_le (G.activeRep (earUnion [])) G.vertices

noncomputable def quotientNoOmissions (G : Graph) (F : G.Mask) (e : G.Edge) : QuotientVertices (G.collapse F) where
  active := G.activeRep F
  omitted := fun _ => false
  inside := by simp
  root := G.representative F (G.tail e)
  rootActive := decide_eq_true (G.representative_idem _ _)
  rootKept := rfl
  ends := fun j _ => ⟨decide_eq_true (G.representative_idem F (G.tail j)),decide_eq_true (G.representative_idem F (G.head j))⟩
  representativeEdge := fun _ => e
  thread := by simp

theorem single_factor_ear_row (sz : SongZhuUnit) (ja : Jaeger) (G : Graph) (F : G.Mask)
    (ef : G.Even F) (odd : G.OddFiveAfter F) (e : G.Edge) (C : G.Cover) (short : IsShortest C) :
    6*C.length+5*G.size F+3 ≤ 11*G.m+3*G.n := by
  obtain ⟨es,s,h,budget⟩ := G.ear_decomposition F ef
  let k := (G.representatives F).length
  have even : G.Even (earUnion es) := h ▸ ef
  have odd' : G.OddFiveAfter (earUnion es) := h ▸ odd
  obtain ⟨A,ha⟩ := s.first_cover sz ja even odd'
  let verts := quotientNoOmissions G (earUnion es) e
  have act : (G.vertices.filter verts.active).length=k+0 := by simp [verts,quotientNoOmissions,k,representatives,h]
  have no : (G.vertices.filter verts.omitted).length=0 := by rw [List.filter_eq_nil_iff.mpr (by simp [verts,quotientNoOmissions])]; rfl
  obtain ⟨B,hb⟩ := s.forest_cover ja even odd' verts k 0 act no
  let ls := es.map G.size
  have cost : G.earCost es=(ls.map (· - 1)).sum := by simp [earCost,ls,nsum,List.map_map,Function.comp_def]
  have length : G.size F=ls.sum := h ▸ s.total_length
  have pos : ∀ l ∈ ls, 1 ≤ l := s.positive
  have ec := Ear.ear_count ls pos
  have rs := Ear.sum_residues ls pos
  have rd := Ear.rounding ls pos
  have aa : A.length+ls.sum ≤ 2*G.m+2*(ls.map (fun l => (l-1)/4)).sum := by simpa [ls,List.map_map,Function.comp_def] using ha
  have bb : B.length+3 ≤ G.m+3*k+0+(ls.map (· / 2)).sum := by simpa [ls,List.map_map,Function.comp_def] using hb
  have ac := short A; have bc := short B
  change k+G.earCost es ≤ G.n at budget; omega

/-- R1 inequality (1) on nonempty graphs of minimum degree at least three. -/
theorem minimum_degree_ear_bound (ed : Edmonds) (ja : Jaeger) (sz : SongZhuUnit)
    (G : Graph) (br : G.Bridgeless) (pos : 1 ≤ G.m) (minDeg : ∀ v, 3 ≤ G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤
      29*(G.m:Rat)/18-(2*(G.m:Rat)-3*(G.n:Rat))/6-1/2 := by
  obtain ⟨H,D,factor,valid,_,mean⟩ := spanning_factors ed G br minDeg
  obtain ⟨M,hm⟩ := D.nonempty
  obtain ⟨even,odd,_⟩ := valid M hm
  obtain ⟨q,nz⟩ := exterior_flow ja G _ odd
  obtain ⟨C,shortest⟩ := shortest_exists (coverA _ even q nz)
  have each (M : H.Mask) (hm : M ∈ D.outcomes) :
      6*(C.length:Rat)+3+5*(G.size (factor M):Rat) ≤ 11*(G.m:Rat)+3*(G.n:Rat) := by
    obtain ⟨ef,odd,_⟩ := valid M hm
    have h := single_factor_ear_row sz ja G _ ef odd ⟨0,pos⟩ C shortest
    have hc : 6*(C.length:Rat)+5*(G.size (factor M):Rat)+3 ≤ 11*(G.m:Rat)+3*(G.n:Rat) := by exact_mod_cast h
    grind
  have avg := D.mono each
  simp only [Distribution.add,Distribution.scale,Distribution.const,mean] at avg
  exact ⟨C,shortest,by grind⟩

end ShortestCycleCover.Graph
