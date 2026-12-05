import ShortestCycleCover.GeneralProjection

namespace ShortestCycleCover.Graph

theorem used_low_count (G : Graph) : G.withoutIsolates.lowCount=G.lowCount := by
  unfold lowCount; simp only [← nsum_bool]
  have h (i : G.withoutIsolates.Vertex) : G.withoutIsolates.wholeDegree i=G.wholeDegree (G.usedVertices.get i) := G.used_degree _ _
  change nsum (List.finRange G.usedVertices.length) _=_
  have idx : nsum (List.finRange G.usedVertices.length) (fun i => (decide (G.wholeDegree (G.usedVertices.get i)=2)).toNat)=
      nsum G.usedVertices (fun v => (decide (G.wholeDegree v=2)).toNat) := nsum_indices G.usedVertices (fun v => (decide (G.wholeDegree v=2)).toNat)
  simp only [h,idx]; change nsum (G.vertices.filter _) _=_
  rw [sum_filter]; apply nsum_congr; intro v _
  by_cases pos : 0<G.wholeDegree v
  · simp [pos]
  · have zero : G.wholeDegree v=0 := by omega
    simp [zero]

theorem degree_surplus_balance (G : Graph) (minTwo : ∀ v,2≤G.wholeDegree v) :
    G.degreeSurplus+3*G.n=2*G.m+G.lowCount := by
  have eq (v : G.Vertex) : (G.wholeDegree v-3)+3=G.wholeDegree v+(decide (G.wholeDegree v=2)).toNat := by
    have := minTwo v
    by_cases two : G.wholeDegree v=2 <;> simp [two] <;> omega
  have h := nsum_congr G.vertices (fun v _ => eq v)
  simpa only [degreeSurplus,lowCount,nsum_add,nsum_const,nsum_bool,G.whole_handshake,List.length_finRange] using h

/-- The first ear row includes pure circuits, isolated vertices and disjoint components. -/
theorem first_ear_row (ed : Edmonds) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph) (br : G.Bridgeless) (pos : 1≤G.m) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(29*(G.m:Rat)+(G.lowCount:Rat))/18-(G.degreeSurplus:Rat)/6-1/2 := by
  let H := G.withoutIsolates
  have low := G.used_low_count
  have surplus := G.used_surplus
  change H.lowCount=_ at low; change H.degreeSurplus=_ at surplus
  have minTwo := G.used_minimum_two br
  have balance := H.degree_surplus_balance minTwo
  have cast : (H.degreeSurplus:Rat)+3*(H.n:Rat)=2*(G.m:Rat)+(H.lowCount:Rat) := by exact_mod_cast balance
  by_cases high : ∃ v,3≤H.wholeDegree v
  · obtain ⟨C,shortest,cost⟩ := general_ear_row ed sz ja H (G.used_bridgeless br) minTwo high
    change (C.length:Rat)≤(29*(G.m:Rat)+(H.lowCount:Rat))/18-(2*(G.m:Rat)-3*(H.n:Rat)+(H.lowCount:Rat))/6-1/2 at cost
    exact ⟨G.restoreIsolates C,G.restore_shortest C shortest,by change (C.length:Rat)≤_; rw [← low,← surplus]; grind⟩
  · have deg (v : H.Vertex) : H.wholeDegree v=2 := by
      have lo : 2≤H.wholeDegree v := minTwo v; have no : ¬3≤H.wholeDegree v := fun hv => high ⟨v,hv⟩; omega
    obtain ⟨C,shortest,len,_⟩ := circuit_log_bound H pos deg
    have noSurplus : H.degreeSurplus=0 := nsum_zero _ _ (by intro v _; rw [deg])
    have mpos : 1≤(G.m:Rat) := by exact_mod_cast pos
    have nonneg : 0≤(G.lowCount:Rat) := by exact_mod_cast Nat.zero_le _
    have length : (C.length:Rat)=(G.m:Rat) := by exact_mod_cast len
    exact ⟨G.restoreIsolates C,G.restore_shortest C shortest,by
      change (C.length:Rat)≤_; rw [← surplus,noSurplus]; grind⟩

end ShortestCycleCover.Graph
