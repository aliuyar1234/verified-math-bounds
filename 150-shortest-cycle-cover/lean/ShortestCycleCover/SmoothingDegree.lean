import ShortestCycleCover.Smoothing

namespace ShortestCycleCover.Graph.Smoothing

variable {G : Graph} (a : Smoothing G)

/-- Contribution from all surviving old half-edges at a vertex. -/
def residual (f : a.graph.Mask) (v : G.Vertex) :=
  nsum a.graph.edges (fun i => if f i then G.incidences v (a.keep.get i) else 0)

def bitLift (f : a.graph.Mask) (b : Bool) : G.Mask :=
  fun i => if h : i=a.edge then b else f (a.index i h)

theorem lift_degree (f : a.graph.Mask) (b : Bool) (v : G.Vertex) :
    G.degree (a.bitLift f b) v=a.residual f v+b.toNat*G.incidences v a.edge := by
  let value := fun i => if a.bitLift f b i then G.incidences v i else 0
  have eq (i : a.graph.Edge) : a.bitLift f b (a.keep.get i)=f i := by
    unfold bitLift; rw [dite_eq_right (a.get_ne i),a.index_get]
  change nsum G.edges value=_
  rw [a.partition value]
  change nsum a.graph.edges (fun i => if a.bitLift f b (a.keep.get i) then _ else 0)+_ = _
  simp only [eq]
  cases b <;> simp [value,bitLift,residual]

theorem reindexed (f : a.graph.Mask) (v : G.Vertex) :
    a.graph.degree f v=(if a.far=v then a.residual f a.low else 0)+
      (if a.low=v then 0 else a.residual f v) := by
  have endpoint (x : G.Vertex) : (decide (a.merge x=v)).toNat=
      (if a.far=v then (decide (x=a.low)).toNat else 0)+(if a.low=v then 0 else (decide (x=v)).toNat) := by
    by_cases xl : x=a.low <;> by_cases lv : a.low=v <;> by_cases fv : a.far=v <;> simp_all [merge]
  by_cases fv : a.far=v <;> by_cases lv : a.low=v
  all_goals
    simp only [fv,lv,↓reduceIte,Nat.zero_add,Nat.add_zero]
    unfold Graph.degree
    try unfold residual
    try rw [← nsum_add]
    first
    | apply nsum_congr; intro i _; change (if f i then (decide (a.merge _=v)).toNat+(decide (a.merge _=v)).toNat else 0)=_
      simp only [endpoint,fv,lv,↓reduceIte,Nat.zero_add,Nat.add_zero]; cases f i <;> simp [incidences] <;> omega
    | apply nsum_zero; intro i _; change (if f i then (decide (a.merge _=v)).toNat+(decide (a.merge _=v)).toNat else 0)=_
      simp [endpoint,fv,lv]

theorem full_degrees (v : G.Vertex) : a.graph.wholeDegree v=if a.low=v then 0 else G.wholeDegree v := by
  have base := a.lift_degree (fun _ => true) true v
  have ones : a.bitLift (fun _ => true) true=(fun _ => true) := by
    funext i; by_cases eq : i=a.edge <;> simp [bitLift,eq]
  rw [ones,a.incidences_edge] at base
  change G.wholeDegree v=_ at base
  have rem : a.residual (fun _ => true) a.low=(if a.low=a.far then 0 else 1) := a.remaining
  change a.graph.degree _ v=_
  rw [a.reindexed,rem]
  by_cases lv : a.low=v <;> by_cases fv : a.far=v <;> by_cases same : a.low=a.far <;>
    simp_all [Nat.add_comm]

theorem restore_even (f : a.graph.Mask) (b : Bool) (even : a.graph.Even f)
    (low : a.residual f a.low=(if a.low=a.far then 0 else b.toNat)) : G.Even (a.bitLift f b) := by
  apply (G.even_iff_degree _).mpr; intro w
  have before := (a.graph.even_iff_degree f).mp even w
  rw [a.reindexed,low] at before
  rw [a.lift_degree,a.incidences_edge]
  by_cases lv : a.low=w
  · subst w
    by_cases eq : a.low=a.far
    · cases b <;> simp_all
    · have rev := Ne.symm eq
      cases b <;> simp_all
  · by_cases fv : a.far=w <;> by_cases eq : a.low=a.far <;> cases b <;> simp_all [Nat.add_comm]

theorem residual_mate (j : a.graph.Edge) (star : ∀ i, G.incidences a.low (a.keep.get i)=if j=i then 1 else 0)
    (f : a.graph.Mask) : a.residual f a.low=(f j).toNat := by
  have eq (i : a.graph.Edge) : (if f i then G.incidences a.low (a.keep.get i) else 0)=(if j=i then (f i).toNat else 0) := by
    rw [star]; by_cases ij : j=i <;> cases f i <;> simp [ij]
  simp only [residual,eq,nsum_pick _ (List.nodup_finRange _) _,List.mem_finRange,↓reduceIte]

theorem residual_loop (loop : a.low=a.far) (f : a.graph.Mask) : a.residual f a.low=0 := by
  have h := a.remaining; rw [ite_eq_left loop] at h
  have le : a.residual f a.low≤nsum a.graph.edges (fun i => G.incidences a.low (a.keep.get i)) := by
    apply nsum_mono; intro i _; split <;> omega
  omega

end ShortestCycleCover.Graph.Smoothing
