import ShortestCycleCover.QuotientPalette
import ShortestCycleCover.Projection

namespace ShortestCycleCover.Graph

theorem EarSchedule.positive {G : Graph} {ears : List G.Mask} (s : EarSchedule G ears) :
    ∀ l ∈ ears.map G.size, 1 ≤ l := by
  induction s with
  | nil => simp
  | cons _ circ _ ih =>
    intro l hl; rcases List.mem_cons.mp hl with rfl | hl
    · exact circ.1
    · exact ih _ hl

/-- Vertex partition for a reverse ear schedule. Each internal list is indexed
    by all but one edge of that ear. Roots are counted once per factor component. -/
structure EarFactor (G : Graph) where
  ears : List G.Mask
  schedule : G.EarSchedule ears
  even : G.Even (earUnion ears)
  odd : G.OddFiveAfter (earUnion ears)
  quotient : QuotientVertices (G.collapse (earUnion ears))
  roots : List G.Vertex
  newVertex : (C : G.Mask) → Fin (G.size C-1) → G.Vertex
  partition : G.vertices.Perm ((G.vertices.filter quotient.omitted) ++ roots ++
    ears.flatMap (fun C => (List.finRange (G.size C-1)).map (newVertex C)))
  active : (G.vertices.filter quotient.active).length=roots.length+(G.vertices.filter quotient.omitted).length

def EarFactor.omitted {G : Graph} (s : EarFactor G) := (G.vertices.filter s.quotient.omitted).length
def EarFactor.factorSize {G : Graph} (s : EarFactor G) := G.size (earUnion s.ears)

theorem EarFactor.count {G : Graph} (s : EarFactor G) :
    G.n=s.omitted+s.roots.length+((s.ears.map G.size).map (· - 1)).sum := by
  have h := s.partition.length_eq
  simpa [Nat.add_assoc,omitted,vertices,List.length_flatMap,List.map_map,Function.comp_def] using h

theorem EarFactor.pointwise (sz : SongZhuUnit) (ja : Jaeger) {G : Graph} (s : EarFactor G)
    (C : G.Cover) (short : IsShortest C) :
    (C.length:Rat) ≤ (11/6)*G.m+(-5/6)*s.factorSize+(1/2)*G.n+(-1/3)*s.omitted-1/2 := by
  obtain ⟨A,ha⟩ := s.schedule.first_cover sz ja s.even s.odd
  obtain ⟨B,hb⟩ := s.schedule.forest_cover ja s.even s.odd s.quotient s.roots.length s.omitted s.active rfl
  have a := short A; have b := short B
  have h := Ear.combine_ears C.length G.m G.n s.omitted s.roots.length (s.ears.map G.size)
    s.schedule.positive s.count (by simp only [List.map_map,Function.comp_def]; omega)
    (by simp only [List.map_map,Function.comp_def]; omega)
  simpa [factorSize,s.schedule.total_length] using h

theorem ear_factor_bound (sz : SongZhuUnit) (ja : Jaeger) {G : Graph} (D : Distribution (EarFactor G))
    (n₂ s : Rat) (degree : 3*(G.n:Rat)=2*(G.m:Rat)+n₂-s)
    (factorMean : D.mean (fun f => (f.factorSize:Rat))=2*(G.m:Rat)/3)
    (omittedMean : D.mean (fun f => (f.omitted:Rat))=n₂/3) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (29*(G.m:Rat)+n₂)/18-s/6-1/2 := by
  obtain ⟨f,_⟩ := D.nonempty
  obtain ⟨initial,_⟩ := f.schedule.first_cover sz ja f.even f.odd
  obtain ⟨C,short⟩ := shortest_exists initial
  refine ⟨C,short,Ear.matching_average D _ _ _ _ _ _ _ degree factorMean omittedMean ?_⟩
  intro f _
  have := f.pointwise sz ja C short; grind

structure ThreadCircuit (G : Graph) where
  mask : G.Mask
  even : G.Even mask
  geometry : ThreadGeometry G mask

inductive DisjointCircuits (G : Graph) : List (ThreadCircuit G) → Prop
  | nil : DisjointCircuits G []
  | cons {c cs} (apart : ∀ e, c.mask e=true → earUnion (cs.map ThreadCircuit.mask) e=false)
      (tail : DisjointCircuits G cs) : DisjointCircuits G (c::cs)

theorem DisjointCircuits.size {G : Graph} {cs : List (ThreadCircuit G)} (d : DisjointCircuits G cs) :
    G.size (earUnion (cs.map ThreadCircuit.mask)) = nsum cs (fun c => G.size c.mask) := by
  induction d with
  | nil => exact EarSchedule.total_length (G:=G) .nil
  | cons apart _ ih =>
    simp only [List.map_cons, earUnion, nsum_cons]
    rw [sizes_disjoint _ _ apart,ih]

theorem DisjointCircuits.even {G : Graph} {cs : List (ThreadCircuit G)} (d : DisjointCircuits G cs) :
    G.Even (earUnion (cs.map ThreadCircuit.mask)) := by
  induction d with
  | nil => exact G.even_empty
  | @cons c cs apart _ ih =>
    have eq : earUnion ((c::cs).map ThreadCircuit.mask) =
        (fun e => c.mask e ^^ earUnion (cs.map ThreadCircuit.mask) e) := by
      funext e; have h := apart e
      cases a : c.mask e <;> cases b : earUnion (cs.map ThreadCircuit.mask) e <;> simp_all [earUnion,unionMask]
    rw [eq]; exact even_xor c.even ih

theorem DisjointCircuits.repair (sz : SongZhuThreads) {G : Graph} {cs : List (ThreadCircuit G)}
    (d : DisjointCircuits G cs) (q : G.Flow) (v : Nat) (bound : ∀ c ∈ cs, c.geometry.j ≤ v) :
    let F := earUnion (cs.map ThreadCircuit.mask)
    ∃ t : G.Flow, sameOutside F q t ∧ 4*zeros F t*LogSaving.K v+G.size F ≤ G.size F*LogSaving.K v := by
  induction d generalizing q with
  | nil =>
    refine ⟨q,fun _ _ => rfl,?_⟩
    have szero : G.size (fun _ => false)=0 := by unfold Graph.size; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
    have zz : zeros (fun _ => false) q=0 := by simpa [zeros] using szero
    change 4*zeros (fun _ => false) q*_+G.size (fun _ => false) ≤ _
    rw [zz,szero]; simp
  | @cons c cs apart _ ih =>
    let F := earUnion (cs.map ThreadCircuit.mask)
    obtain ⟨r,rext,localBound⟩ := local_thread_saving sz c.even c.geometry q
    obtain ⟨t,text,tailBound⟩ := ih r (fun x hx => bound x (by simp [hx]))
    have kz := LogSaving.K_pos c.geometry.j
    have kmono := LogSaving.K_mono (bound c (by simp))
    have four : 4*zeros c.mask r ≤ G.size c.mask := by
      by_cases good : 4*zeros c.mask r ≤ G.size c.mask
      · exact good
      · have bad := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge good) kz
        omega
    have major := Nat.mul_le_mul_left (G.size c.mask-4*zeros c.mask r) kmono
    have eq : G.size c.mask-4*zeros c.mask r+4*zeros c.mask r=G.size c.mask := by omega
    have eq₁ := congrArg (fun x => x*LogSaving.K c.geometry.j) eq
    have eq₂ := congrArg (fun x => x*LogSaving.K v) eq
    have localV : 4*zeros c.mask r*LogSaving.K v+G.size c.mask ≤ G.size c.mask*LogSaving.K v := by grind
    have zs : zeros c.mask t=zeros c.mask r := zeros_local (fun e he => (text e (apart e he)).symm)
    refine ⟨t,?_,?_⟩
    · intro e he
      have hh : c.mask e=false ∧ F e=false := by simpa [earUnion,unionMask,F] using he
      exact (rext e hh.1).trans (text e hh.2)
    · change 4*zeros (unionMask c.mask F) t*LogSaving.K v + G.size (unionMask c.mask F) ≤ G.size (unionMask c.mask F)*LogSaving.K v
      rw [ear_zero_split _ F _ apart,sizes_disjoint _ F apart,zs]
      change 4*(zeros c.mask r+zeros F t)*LogSaving.K v+(G.size c.mask+G.size F) ≤
        (G.size c.mask+G.size F)*LogSaving.K v
      change 4*zeros F t*LogSaving.K v+G.size F ≤ G.size F*LogSaving.K v at tailBound
      grind

theorem graph_thread_cover (sz : SongZhuThreads) (ja : Jaeger) {G : Graph} (cs : List (ThreadCircuit G))
    (disjoint : DisjointCircuits G cs) (v : Nat) (bound : ∀ c ∈ cs, c.geometry.j ≤ v)
    (odd : G.OddFiveAfter (earUnion (cs.map ThreadCircuit.mask)))
    (large : 2*G.m ≤ 3*G.size (earUnion (cs.map ThreadCircuit.mask))) :
    ∃ C : G.Cover, IsShortest C ∧ 3*C.length ≤ 5*G.m ∧ G.m ≤ (5*G.m-3*C.length)*LogSaving.K v := by
  let F := earUnion (cs.map ThreadCircuit.mask)
  obtain ⟨q,ext⟩ := exterior_flow ja G _ odd
  obtain ⟨t,agree,counts⟩ := disjoint.repair sz q v bound
  have nz (e : G.Edge) (he : F e=false) := (agree e he).symm.trans (ext e he)
  let A := coverA F disjoint.even t nz
  have la := coverA_length F disjoint.even t nz
  change A.length+G.size F=2*G.m+2*zeros F t at la
  obtain ⟨C,shortest⟩ := shortest_exists A
  have cheap := shortest A
  change 4*zeros F t*LogSaving.K v+G.size F ≤ G.size F*LogSaving.K v at counts
  change 2*G.m ≤ 3*G.size F at large
  have four : 4*zeros F t ≤ G.size F := by
    by_cases h : 4*zeros F t ≤ G.size F
    · exact h
    · have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) (LogSaving.K_pos v)
      omega
  have gap : 3*C.length ≤ 5*G.m := by omega
  exact ⟨C,shortest,gap,LogSaving.cover_gain G.m C.length (5*G.m-3*C.length) (G.size F) (zeros F t) (LogSaving.K v) (by omega) large (by omega) counts⟩

end ShortestCycleCover.Graph
