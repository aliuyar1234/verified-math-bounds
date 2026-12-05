import ShortestCycleCover.MinimumDegreeBound
import ShortestCycleCover.SmoothingCover
import ShortestCycleCover.Isolates

namespace ShortestCycleCover.Graph

/-- Total excess above degree three. Isolated vertices make no contribution. -/
def degreeSurplus (G : Graph) := nsum G.vertices (fun v => G.wholeDegree v-3)

theorem weighted_minimum_three (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (mindeg : ∀ v,3≤G.wholeDegree v) (extra : List G.Edge) :
    ∃ B : G.Cover, 135*multiplicityCost B extra≤212*G.m+59*G.degreeSurplus+300*extra.length := by
  by_cases pos : 1≤G.m
  · obtain ⟨A,_,_⟩ := minimum_degree_ear_bound ed ja sz G br pos mindeg
    obtain ⟨L,⟨B,eq⟩,minimal⟩ := min_exists (fun k => ∃ C : G.Cover,multiplicityCost C extra=k) ⟨A,rfl⟩
    obtain ⟨H,expand,c,bri⟩ := cubic_expansion G br mindeg
    have emptyForest : G.Forest (fun _ => false) := by
      intro f sub _ i; cases h : f i with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion (sub i h))
    obtain ⟨embed,D,inj,ev,forest,off,onto,size⟩ := expand.forest_embedding (fun _ => false) emptyForest
    let ix := fun i => H.realIndex D (embed i) (off i)
    have core (C : (H.core D).Cover) : L≤C.length+nsum (extra.map ix) C.multiplicity := by
      obtain ⟨P,len,point⟩ := core_cover_on_original embed inj ev D off onto C
      have h := minimal _ ⟨P,rfl⟩
      change L≤P.length+nsum extra P.multiplicity at h
      rw [len,show P.multiplicity=(fun i => C.multiplicity (ix i)) from funext point] at h
      simpa only [nsum,List.map_map,Function.comp_def] using h
    have weighted := projection_average ed fig sz H c bri D forest (extra.map ix) L core
    have surplus : G.degreeSurplus+3*G.n=2*G.m := by
      have h := nsum_congr G.vertices (f:=fun v => (G.wholeDegree v-3)+3) (g:=G.wholeDegree)
        (fun v _ => Nat.sub_add_cancel (mindeg v))
      simpa only [degreeSurplus,nsum_add,nsum_const,vertices,List.length_finRange,G.whole_handshake] using h
    have zero : G.size (fun _ => false)=0 := by unfold Graph.size; simp
    rw [zero,Nat.zero_add] at size
    have count := expand.counts.1
    have dm : H.size D=G.degreeSurplus := by omega
    have hm : (H.m:Rat)=(G.m:Rat)+(G.degreeSurplus:Rat) := by exact_mod_cast (show H.m=G.m+G.degreeSurplus by omega)
    rw [dm,hm,List.length_map,← eq] at weighted
    have final : 135*(multiplicityCost B extra:Rat)≤212*(G.m:Rat)+59*(G.degreeSurplus:Rat)+300*(extra.length:Rat) := by grind
    exact ⟨B,by exact_mod_cast final⟩
  · have no : ∀ i : G.Edge, False := fun i => by have h := i.isLt; omega
    have ev : G.Even (fun _ => false) := G.even_empty
    let B : G.Cover := ⟨_,_,_,ev,ev,ev,fun i => (no i).elim⟩
    have zero (xs : List G.Edge) : nsum xs B.multiplicity=0 := nsum_zero xs _ (fun i _ => (no i).elim)
    refine ⟨B,?_⟩
    change 135*(nsum G.edges _+nsum extra _)≤_
    rw [zero,zero]; omega

theorem used_surplus (G : Graph) : G.withoutIsolates.degreeSurplus=G.degreeSurplus := by
  change nsum (List.finRange G.usedVertices.length) _=_
  have h (i : G.withoutIsolates.Vertex) : G.withoutIsolates.wholeDegree i=G.wholeDegree (G.usedVertices.get i) := G.used_degree _ _
  have idx : nsum (List.finRange G.usedVertices.length) (fun i => G.wholeDegree (G.usedVertices.get i)-3)=
      nsum G.usedVertices (fun v => G.wholeDegree v-3) := nsum_indices G.usedVertices (fun v => G.wholeDegree v-3)
  simp only [h,idx]
  change nsum (G.vertices.filter _) _=nsum G.vertices _
  rw [sum_filter]; apply nsum_congr; intro v _
  by_cases p : 0<G.wholeDegree v <;> simp [p] <;> omega

theorem Smoothing.statistics {G : Graph} (a : Smoothing G) :
    a.graph.lowCount+1=G.lowCount ∧ a.graph.degreeSurplus=G.degreeSurplus := by
  have pick := nsum_pick G.vertices (List.nodup_finRange _) a.low (fun _ => 1)
  simp only [List.mem_finRange,↓reduceIte] at pick
  constructor
  · unfold lowCount; simp only [← nsum_bool]
    change nsum G.vertices _+1=nsum G.vertices _
    rw [← pick,← nsum_add]; apply nsum_congr; intro w _
    by_cases h : a.low=w
    · subst w; simp [a.full_degrees,a.degree]
    · simp [a.full_degrees,h]
  · unfold degreeSurplus; apply nsum_congr; intro w _
    by_cases h : a.low=w
    · subst w; simp [a.full_degrees,a.degree]
    · simp [a.full_degrees,h]

/-- The weighted second row holds on the supplied multigraph, with or
    without a nonempty high-degree core. Repetitions in the list count
    extra copies of the corresponding edge in a subdivision. -/
theorem weighted_projection_row (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (ja : Jaeger)
    (G : Graph) (br : G.Bridgeless) (extra : List G.Edge) :
    ∃ C : G.Cover, 135*multiplicityCost C extra≤212*G.m+88*G.lowCount+59*G.degreeSurplus+300*extra.length := by
  classical
  by_cases has : ∃ v, G.wholeDegree v=2
  · obtain ⟨v,two⟩ := has
    obtain ⟨s⟩ := smooth_at v two
    obtain ⟨ys,cap,restore⟩ := s.restore extra
    have size := s.counts
    obtain ⟨B,cost⟩ := weighted_projection_row ed fig sz ja s.graph (s.bridgeless br) ys
    obtain ⟨C,pay⟩ := restore B
    obtain ⟨low,excess⟩ := s.statistics
    exact ⟨C,by omega⟩
  · have deg (i : G.withoutIsolates.Vertex) : 3≤G.withoutIsolates.wholeDegree i := by
      have lo := G.used_minimum_two br i
      have zero : G.withoutIsolates.wholeDegree i≠2 := fun eq => has ⟨G.usedVertices.get i,(G.used_degree _ i).symm.trans eq⟩
      omega
    obtain ⟨C,cost⟩ := weighted_minimum_three ed fig sz ja G.withoutIsolates (G.used_bridgeless br) deg extra
    rw [G.used_surplus] at cost
    change 135*multiplicityCost C extra≤212*G.m+59*G.degreeSurplus+300*extra.length at cost
    exact ⟨G.restoreIsolates C,by change 135*multiplicityCost C extra≤_; omega⟩
termination_by G.m
decreasing_by exact Nat.lt_of_succ_le (Nat.le_of_eq s.counts)

theorem second_projection_row (ed : Edmonds) (fig : LukotkaFigure) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(212*(G.m:Rat)+88*(G.lowCount:Rat)+59*(G.degreeSurplus:Rat))/135 := by
  obtain ⟨A,upper⟩ := weighted_projection_row ed fig sz ja G br []
  obtain ⟨C,shortest⟩ := shortest_exists A
  simp only [multiplicityCost,nsum_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] at upper
  have h : 135*C.length≤212*G.m+88*G.lowCount+59*G.degreeSurplus := by have := shortest A; omega
  have cast : 135*(C.length:Rat)≤212*(G.m:Rat)+88*(G.lowCount:Rat)+59*(G.degreeSurplus:Rat) := by exact_mod_cast h
  exact ⟨C,shortest,by grind⟩

end ShortestCycleCover.Graph
