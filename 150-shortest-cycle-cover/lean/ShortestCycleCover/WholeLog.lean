import ShortestCycleCover.LocalLog
import ShortestCycleCover.Isolates
import ShortestCycleCover.LogAsymptotic

namespace ShortestCycleCover.Graph

theorem repair_all_circuits (sz : SongZhuSwitch) (G : Graph) (F : G.Mask) (ef : G.Even F)
    (q : G.Flow) (minTwo : ∀ v, 2≤G.wholeDegree v) (high : 1 ≤ G.highCount) :
    ∃ t : G.Flow, sameOutside F q t ∧
      4*zeros F t*LogSaving.K G.highCount+G.size F ≤ G.size F*LogSaving.K G.highCount := by
  by_cases pos : 0<G.size F
  · obtain ⟨C,part,circ⟩ := circuit_in_even ef pos
    let rest := surviving F C
    have eq (e : G.Edge) : rest e=(F e ^^ C e) := by
      have := part e; cases a : F e <;> cases b : C e <;> simp_all [rest,surviving]
    have even : G.Even rest := by rw [funext eq]; exact even_xor ef (circuit_even circ)
    have apart (e : G.Edge) (he : C e=true) : rest e=false := by simp [rest,surviving,he]
    have all : F=unionMask C rest := by
      funext e; have := part e; cases a : F e <;> cases b : C e <;> simp_all [unionMask,rest,surviving]
    have size := sizes_disjoint C rest apart
    rw [← all] at size
    have smaller : G.size rest<G.size F := by have positive := circ.1; omega
    obtain ⟨q',first,charge⟩ := all_circuit_gain sz C circ q minTwo high
    obtain ⟨t,second,remaining⟩ := repair_all_circuits sz G rest even q' minTwo high
    have stable : zeros C t=zeros C q' := zeros_local (fun i hi => (second i (apart _ hi)).symm)
    have zerosEq := ear_zero_split C rest t apart
    rw [← all,stable] at zerosEq
    refine ⟨t,?_,?_⟩
    · intro e off; have h := part e
      have c0 : C e=false := by cases b : C e <;> simp_all
      have r0 : rest e=false := by simp [rest,surviving,off]
      exact (first e c0).trans (second e r0)
    · rw [zerosEq,size]; grind
  · have zero : G.size F=0 := by omega
    have used : zeros F q ≤ G.size F := size_mono (G:=G) (fun _ h => ((Bool.and_eq_true _ _).mp h).1)
    have z : zeros F q=0 := by omega
    exact ⟨q,fun _ _ => rfl,by rw [zero,z]; simp⟩
termination_by G.size F
decreasing_by exact smaller

theorem logarithmic_high (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1 ≤ G.m) (minTwo : ∀ v, 2 ≤ G.wholeDegree v)
    (high : ∃ v, 3 ≤ G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧
      let k := 5*G.m-3*C.length
      2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) := by
  obtain ⟨H,D,factor,valid,_,mean,_⟩ := factors_with_omissions ed G br minTwo
  obtain ⟨M,hm,large⟩ := D.at_least_mean (fun M => (G.size (factor M):Rat))
  rw [mean] at large
  let F := factor M
  obtain ⟨even,odd,_⟩ := valid M hm
  obtain ⟨v,hv⟩ := high
  have hpos : 1 ≤ G.highCount := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hv⟩)
  obtain ⟨q,nz⟩ := exterior_flow ja G F odd
  obtain ⟨t,agree,counts⟩ := repair_all_circuits sz G F even q minTwo hpos
  have full (e : G.Edge) (he : F e=false) : t.support e=true := (agree e he).symm.trans (nz e he)
  let A := coverA F even t full
  have length := coverA_length F even t full
  change A.length+G.size F=2*G.m+2*zeros F t at length
  obtain ⟨C,shortest,ear⟩ := general_ear_row ed sz.toSongZhuUnit ja G br minTwo ⟨v,hv⟩
  have cmp := shortest A
  have big : 2*G.m ≤ 3*G.size F := by
    exact_mod_cast (show 2*(G.m:Rat) ≤ 3*(G.size F:Rat) by change _ ≤ (G.size F:Rat) at large; grind)
  have four : 4*zeros F t ≤ G.size F := by
    by_cases h : 4*zeros F t ≤ G.size F
    · exact h
    · have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) (LogSaving.K_pos G.highCount); omega
  let k := 5*G.m-3*C.length
  have deficit : k+3*C.length=5*G.m := by dsimp [k]; omega
  have cover := LogSaving.cover_gain G.m C.length k (G.size F) (zeros F t) (LogSaving.K G.highCount)
    deficit big (by omega) counts
  obtain ⟨count,low,hs⟩ := degree_counts G minTwo
  let s := 2*G.m+G.lowCount-3*G.n
  have degree : 3*G.highCount+s=2*(G.m-G.lowCount) := by dsimp [s]; omega
  have nn : s+3*G.n=2*G.m+G.lowCount := by dsimp [s]; omega
  have rat : (s:Rat)+3*(G.n:Rat)=2*(G.m:Rat)+(G.lowCount:Rat) := by exact_mod_cast nn
  change _ ≤ (29*(G.m:Rat)+(G.lowCount:Rat))/18-(2*(G.m:Rat)-3*(G.n:Rat)+(G.lowCount:Rat))/6-1/2 at ear
  have row : 18*C.length+3*s+9 ≤ 29*G.m+G.lowCount := by
    exact_mod_cast (show 18*(C.length:Rat)+3*(s:Rat)+9 ≤ 29*(G.m:Rat)+(G.lowCount:Rat) by grind)
  have imp := LogSaving.core_implicit G.m k G.highCount (G.m-G.lowCount) s hpos cover degree (by omega)
  exact ⟨C,shortest,imp,LogSaving.strict_power _ _ pos imp⟩

theorem logarithmic_no_isolates (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1 ≤ G.m) (minTwo : ∀ v, 2 ≤ G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧
      let k := 5*G.m-3*C.length
      2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) := by
  by_cases high : ∃ v, 3 ≤ G.wholeDegree v
  · exact logarithmic_high ed sz ja G br pos minTwo high
  · have deg (v : G.Vertex) : G.wholeDegree v=2 := by
      have h := minTwo v; have no : ¬3 ≤ G.wholeDegree v := fun hv => high ⟨v,hv⟩; omega
    obtain ⟨C,shortest,eq,strict⟩ := circuit_log_bound G pos deg
    refine ⟨C,shortest,?_,strict⟩
    have k : 5*G.m-3*C.length=2*G.m := by omega
    rw [k]; exact LogSaving.pure_circuit _

/-- The integer k is three times the saving below five thirds of the edge count.
    Multiplication by two and cubing express the fractional exponents exactly. -/
theorem logarithmic_bound (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1 ≤ G.m) :
    ∃ C : G.Cover, IsShortest C ∧
      let k := 5*G.m-3*C.length
      2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) := by
  obtain ⟨C,shortest,bounds⟩ := logarithmic_no_isolates ed sz ja G.withoutIsolates
    (G.used_bridgeless br) pos (G.used_minimum_two br)
  exact ⟨G.restoreIsolates C,G.restore_shortest C shortest,bounds⟩

/-- The gap has no truncation, even for one edge. The integer logarithm
    version records the asymptotic coefficient for all edge counts at least two. -/
theorem logarithmic_saving (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1 ≤ G.m) :
    ∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧ 2≤k ∧
      2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) ∧
      (2≤G.m → G.m.log2+6 ≤ 4*k+(G.m.log2+1).log2) := by
  obtain ⟨C,shortest,implicitBound,strict⟩ := logarithmic_bound ed sz ja G br pos
  let k := 5*G.m-3*C.length
  change 2*G.m ≤ k*2^(4*k-6) at implicitBound
  have two : 2≤k := by
    by_cases small : k<2
    · have h : k=0 ∨ k=1 := by omega
      rcases h with z|o <;> simp [*] at implicitBound <;> omega
    · omega
  refine ⟨C,k,shortest,?_,two,implicitBound,strict,fun h => LogSaving.asymptotic_twelve _ _ h implicitBound⟩
  dsimp [k] at two ⊢; omega

end ShortestCycleCover.Graph
