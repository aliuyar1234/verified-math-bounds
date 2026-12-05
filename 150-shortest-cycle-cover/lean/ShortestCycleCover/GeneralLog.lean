import ShortestCycleCover.OmittedVertices
import ShortestCycleCover.GraphBounds
import ShortestCycleCover.LogAsymptotic

namespace ShortestCycleCover

theorem Distribution.at_least_mean (D : Distribution α) (f : α → Rat) : ∃ x ∈ D.outcomes, D.mean f ≤ f x := by
  by_cases some : ∃ x ∈ D.outcomes, D.mean f ≤ f x
  · exact some
  · have positive : ∃ x ∈ D.outcomes, 0<D.weight x := by
      by_cases existsWeight : ∃ x ∈ D.outcomes, 0<D.weight x
      · exact existsWeight
      · have zero (x : α) (h : x ∈ D.outcomes) : D.weight x ≤ 0 := by
          have no : ¬0<D.weight x := fun p => existsWeight ⟨x,h,p⟩; grind
        have h := total_mono zero; rw [total_const,D.normalized] at h; grind
    obtain ⟨x,hx,pos⟩ := positive
    have low (y : α) (hy : y ∈ D.outcomes) : f y<D.mean f := by
      have no : ¬D.mean f ≤ f y := fun ge => some ⟨_,hy,ge⟩; grind
    have h : D.mean f<D.mean (fun _ => D.mean f) := by
      apply total_strict
      · intro y hy; exact Rat.mul_le_mul_of_nonneg_left (by have := low y hy; grind) (D.nonnegative y hy)
      · exact ⟨x,hx,Rat.mul_lt_mul_of_pos_left (low x hx) pos⟩
    rw [D.const] at h; grind

namespace Graph

def lowCount (G : Graph) := (G.vertices.filter (fun v => decide (G.wholeDegree v=2))).length
def highCount (G : Graph) := (G.vertices.filter (fun v => decide (3 ≤ G.wholeDegree v))).length

theorem degree_counts (G : Graph) (minTwo : ∀ v, 2 ≤ G.wholeDegree v) :
    G.lowCount+G.highCount=G.n ∧ G.lowCount ≤ G.m ∧ 3*G.n ≤ 2*G.m+G.lowCount := by
  have count : G.lowCount+G.highCount=G.n := by
    unfold lowCount highCount; simp only [← nsum_bool,← nsum_add]
    have one (v : G.Vertex) : (decide (G.wholeDegree v=2)).toNat+(decide (3 ≤ G.wholeDegree v)).toNat=1 := by
      by_cases eq : G.wholeDegree v=2
      · simp [eq]
      · have hi : 3 ≤ G.wholeDegree v := by have := minTwo v; omega
        simp [eq,hi]
    simp only [one,nsum_const,Nat.one_mul,List.length_finRange]
  have ge := nsum_mono (xs:=G.vertices) (f:=fun _ => 2) (g:=G.wholeDegree) (fun v _ => minTwo v)
  rw [nsum_const,List.length_finRange,G.whole_handshake] at ge
  have slack := nsum_mono (xs:=G.vertices) (f:=fun _ => 3)
    (g:=fun v => G.wholeDegree v+(decide (G.wholeDegree v=2)).toNat) (by
      intro v _
      by_cases eq : G.wholeDegree v=2
      · simp [eq]
      · simp [eq]; have := minTwo v; omega)
  rw [nsum_const,List.length_finRange,nsum_add,G.whole_handshake,nsum_bool] at slack
  exact ⟨count,by omega,slack⟩

/-- All the arithmetic and choice of factor are discharged separately. This
    interface asks only for the geometric thread description of a simple circuit. -/
def ThreadDescriptions (G : Graph) := ∀ C : G.Mask, G.Circuit C →
  ∃ g : ThreadGeometry G C, g.j ≤ G.highCount

theorem decompose_factor (G : Graph) (F : G.Mask) (ef : G.Even F) (threads : G.ThreadDescriptions) :
    ∃ cs : List (ThreadCircuit G), DisjointCircuits G cs ∧ earUnion (cs.map ThreadCircuit.mask)=F ∧
      ∀ c ∈ cs, c.geometry.j ≤ G.highCount := by
  by_cases pos : 0<G.size F
  · obtain ⟨C,part,circ⟩ := circuit_in_even ef pos
    obtain ⟨geometry,bound⟩ := threads C circ
    let rest := surviving F C
    have eq (e : G.Edge) : rest e=(F e ^^ C e) := by
      have := part e; cases a : F e <;> cases b : C e <;> simp_all [rest,surviving]
    have even : G.Even rest := by rw [funext eq]; exact even_xor ef (circuit_even circ)
    have less : G.size rest<G.size F := by
      unfold size; simp only [← nsum_bool]; apply count_strict
      · intro e _; unfold rest surviving; cases F e <;> cases C e <;> decide
      · obtain ⟨e,he⟩ := (G.size_positive_iff C).mp circ.1
        exact ⟨e,List.mem_finRange _,by simp [rest,surviving,he,part _ he]⟩
    obtain ⟨cs,disjoint,union,limits⟩ := decompose_factor G rest even threads
    let p : ThreadCircuit G := ⟨C,circuit_even circ,geometry⟩
    refine ⟨p::cs,.cons ?_ disjoint,?_,?_⟩
    · intro e he; rw [union]; change (F e && !C e)=false; change C e=true at he; simp [he]
    · change unionMask C (earUnion (cs.map ThreadCircuit.mask))=F
      rw [union]; funext e
      have := part e; cases a : F e <;> cases b : C e <;> simp_all [unionMask,rest,surviving]
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact bound
      · exact limits _ hx
  · refine ⟨[],.nil,?_,by simp⟩
    funext e; cases he : F e with
    | false => rfl
    | true => exact False.elim (pos ((G.size_positive_iff F).mpr ⟨e,he⟩))
termination_by G.size F
decreasing_by exact less

theorem log_from_threads (ed : Edmonds) (sz : SongZhuThreads) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1 ≤ G.m) (minTwo : ∀ v, 2 ≤ G.wholeDegree v)
    (high : ∃ v, 3 ≤ G.wholeDegree v) (threads : G.ThreadDescriptions) :
    ∃ C : G.Cover, IsShortest C ∧
      let k := 5*G.m-3*C.length
      2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) := by
  obtain ⟨H,D,factor,valid,_,mean,_⟩ := factors_with_omissions ed G br minTwo
  obtain ⟨M,hm,large⟩ := D.at_least_mean (fun M => (G.size (factor M):Rat))
  rw [mean] at large
  obtain ⟨even,odd,_⟩ := valid M hm
  obtain ⟨cs,disjoint,union,limits⟩ := G.decompose_factor _ even threads
  have big : 2*G.m ≤ 3*G.size (factor M) := by
    exact_mod_cast (show 2*(G.m:Rat) ≤ 3*(G.size (factor M):Rat) by grind)
  obtain ⟨C,shortest,gap,fromCover⟩ := graph_thread_cover sz ja cs disjoint G.highCount limits (union ▸ odd) (union ▸ big)
  obtain ⟨A,_,ear⟩ := general_ear_row ed sz.toSongZhuUnit ja G br minTwo high
  have cmp : (C.length:Rat) ≤ (A.length:Rat) := by exact_mod_cast shortest A
  obtain ⟨count,low,hs⟩ := degree_counts G minTwo
  let s := 2*G.m+G.lowCount-3*G.n
  have degree : 3*G.highCount+s=2*(G.m-G.lowCount) := by dsimp [s]; omega
  have nn : s+3*G.n=2*G.m+G.lowCount := by dsimp [s]; omega
  have rat : (s:Rat)+3*(G.n:Rat)=2*(G.m:Rat)+(G.lowCount:Rat) := by exact_mod_cast nn
  change _ ≤ (29*(G.m:Rat)+(G.lowCount:Rat))/18-(2*(G.m:Rat)-3*(G.n:Rat)+(G.lowCount:Rat))/6-1/2 at ear
  have row : 18*C.length+3*s+9 ≤ 29*G.m+G.lowCount := by
    exact_mod_cast (show 18*(C.length:Rat)+3*(s:Rat)+9 ≤ 29*(G.m:Rat)+(G.lowCount:Rat) by grind)
  obtain ⟨v,hv⟩ := high
  have hpos : 1 ≤ G.highCount := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hv⟩)
  have imp := LogSaving.core_implicit G.m (5*G.m-3*C.length) G.highCount (G.m-G.lowCount) s hpos fromCover degree (by omega)
  exact ⟨C,shortest,imp,LogSaving.strict_power _ _ pos imp⟩

end Graph
end ShortestCycleCover
