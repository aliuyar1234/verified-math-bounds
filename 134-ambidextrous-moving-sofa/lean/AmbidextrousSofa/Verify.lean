import AmbidextrousSofa.CoreTree
import AmbidextrousSofa.ConclusionBridge
import AmbidextrousSofa.Individuals
import AmbidextrousSofa.CoreBankAreas
import AmbidextrousSofa.CoreAreas
import AmbidextrousSofa.ActiveAreaRows
import AmbidextrousSofa.PhysicalCases
import AmbidextrousSofa.SixPlanes
import AmbidextrousSofa.Branches
import AmbidextrousSofa.IntegerChecks
import AmbidextrousSofa.FinitePoses

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory

/-- Every physical motion reaching the screening threshold belongs to one of
the remaining orientation cases and has the certified horizontal width. -/
theorem ambidextrous_sofa_reduction {S : Set Plane} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion)
    (area : ENNReal.ofReal (16499 / 10000 : ℝ) ≤ volume S) :
    (∃ (m e : Fin 8) (u v : I), OrientationCase motion S gap m e u v ∧
      excludedPair (m,e) = false) ∧
    ∃ a d : ℝ, Prod.fst '' S = Icc a (a+d) ∧ 16499/10000 ≤ d ∧ d < 5 ∧
      1/d ∈ Icc (1/5 : ℝ) (61/100) := by
  obtain ⟨m,e,u,v,h⟩ := motion.orientation_cases moving compact area
  exact ⟨⟨m,e,u,v,h,motion.case_survives moving area h⟩,motion.width_box moving compact connected area⟩

/-- For each of the 37 excluded case pairs, the physical strip argument
implies a bound strictly stronger than 413/250. -/
theorem ambidextrous_sofa_excluded_case {S : Set Plane} {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) {m e : Fin 8} {u v : I}
    (hcase : OrientationCase motion S gap m e u v) (excluded : excludedPair (m,e) = true) :
    volume S < ENNReal.ofReal (16499/10000 : ℝ) := by
  by_contra! h
  have hh := motion.case_survives moving h hcase
  simp [hh] at excluded

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ambidextrous_sofa_remaining_case_count :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => !excludedPair p).card = 27 := by
  decide +kernel

theorem ambidextrous_sofa_finite_poses {S : Set Plane} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion)
    (area : ENNReal.ofReal (16499/10000 : ℝ) ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (m,e) = false ∧
      FinitePoses S s m e z :=
  Motion.to_finite_poses compact connected moving area

/-- The arithmetic inequalities verified against the supplied rounded rows. -/
theorem ambidextrous_sofa_integer_checks :
    (IntegerChecks.groups.map List.length).sum = 9266 ∧
    IntegerChecks.groups.all (fun rs => rs.all (fun r => r.passes IntegerChecks.rows)) = true :=
  ⟨IntegerChecks.count,IntegerChecks.passed⟩

/-- The selected angle case contains both normalized hallway schedules and,
when present, the two attained strip constraints in the same coordinates. -/
theorem ambidextrous_sofa_case_body {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {a : Motion} (move : AdmitsMotion S g a)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (m,e)=false ∧ CaseBody S s m e z :=
  Motion.to_case_body compact connected move large

/-- The six explicit affine functions on the 44 retained inclinations bound the
ordered energy for every pair of real intercept vectors. -/
theorem ambidextrous_sofa_six_supporting_planes (k : Fin 6) (b c : Fin 44 → ℝ) :
    (Ordered.coefficientsAt k).constant.val+(∑ i, (((Ordered.coefficientsAt k).left i).val*b i+
      ((Ordered.coefficientsAt k).right i).val*c i)) ≤
    Ordered.totalEnergy (fun i => (Schedule.si (Ordered.retainedIndex i):ℝ)/Schedule.co (Ordered.retainedIndex i))
      (fun i => (Schedule.co (Ordered.retainedIndex i):ℝ)/Schedule.si (Ordered.retainedIndex i))
      b c (Ordered.intervalAt k).1 (Ordered.intervalAt k).2 :=
  Ordered.six_planes_support k b c

/-- All recorded comparisons occur exactly once in the 61 concrete branching
proofs, which have 110 terminal leaves. -/
theorem ambidextrous_sofa_certificate_branches :
    IntegerChecks.roots.length=61 ∧
    (IntegerChecks.roots.map (fun p => p.2.size.1)).sum=110 ∧
    IntegerChecks.roots.foldlM (fun k p => p.2.scan k) 0=some 9266 :=
  ⟨IntegerChecks.treeCount,IntegerChecks.leafCount,IntegerChecks.orderedRecords⟩

/-- The measured physical columns satisfy all 45 active ordinary area rows from the
shared certificate bank, on the two grids used by the individual orientation cases. -/
theorem ambidextrous_sofa_active_area_rows {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) (i : Fin 45) (level : Nat) :
    let a := Radix.verifiedAreaIndex i
    let grid : Radix.Grid := ⟨level,a.cells⟩
    let d := 1+2*a.cells+2*(meshAngles grid m e).length+(endColumns b).length
    (IntegerChecks.rows.get a.row).holds (fun j : Fin d => 100000*column b grid j.val) :=
  Radix.active_area_rows_hold b compact large i level

/-- The selected physical turn satisfies all six ordered-area inequalities, with
the actual continuous exterior losses and the exact tabulated plane coefficients. -/
theorem ambidextrous_sofa_core_area_rows {S s m e z T} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : T*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      let used := ps.map (restrictedPose ps)
      2*coreTangent k ps z+2*outsideIntegral used (Ordered.intervalAt k).1 (Ordered.intervalAt k).2+
      2*J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))-2-z ≤
        V (2*Ordered.D coreSlope coreCot coreF coreG-T) z
          (Ordered.edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG) :=
  physical_core_area_rows b hm he large

/-- The selected physical turn satisfies the six exact integer area rows in the
shared row bank, on the 177-column R2 core assignment. -/
theorem ambidextrous_sofa_core_bank_rows {S s m e z} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : (413/250:ℝ)*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      (IntegerChecks.rows.get (Radix.areaBankIndex k)).holds (fun i : Fin 177 => 1000000*coreColumn ps z i.val) :=
  Radix.six_bank_rows_from_sofa b hm he large

/-- The measured physical assignment rules out every one of the 60 individual
orientation pairs. The four remaining pairs share the same 44-angle core. -/
theorem ambidextrous_sofa_four_core_cases {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {a : Motion} (move : AdmitsMotion S g a)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), m.val≤1 ∧ e.val≤1 ∧ CaseBody S s m e z := by
  obtain ⟨m,e,s,z,_,b⟩ := Motion.to_case_body compact connected move large
  obtain ⟨hm,he⟩ := individual_orientation_cases b compact large
  exact ⟨m,e,s,z,hm,he,b⟩

/-- Every compact connected planar sofa admitting a continuous rigid motion through
the separated unit-width Z corridor has area at most 413/250. -/
theorem ambidextrous_sofa_le_413_div_250 {S : Set (ℝ × ℝ)} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) :
    MeasureTheory.volume S ≤ ENNReal.ofReal (413 / 250 : ℝ) :=
  from_core_witness_exclusion (fun _ _ => Radix.CoreTree.no_core_witness) compact connected moving

theorem ambidextrous_sofa_le_real {S : Set (ℝ × ℝ)} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) :
    (MeasureTheory.volume S).toReal ≤ (413 / 250 : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ambidextrous_sofa_le_413_div_250 compact connected moving)
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h

/-- The supremum of the areas of all compact connected bodies admitting such a motion. -/
noncomputable def C41b : ENNReal :=
  sSup {a | ∃ (S : Set (ℝ × ℝ)) (gap : ℝ) (motion : Motion),
    IsCompact S ∧ IsConnected S ∧ AdmitsMotion S gap motion ∧ a=MeasureTheory.volume S}

theorem C41b_le_413_div_250 : C41b ≤ ENNReal.ofReal (413 / 250 : ℝ) := by
  apply sSup_le
  rintro a ⟨S,g,m,hc,hn,hm,rfl⟩
  exact ambidextrous_sofa_le_413_div_250 hc hn hm

#print axioms C41b_le_413_div_250

#print axioms ambidextrous_sofa_le_413_div_250
#print axioms ambidextrous_sofa_le_real

#print axioms ambidextrous_sofa_four_core_cases
#print axioms ambidextrous_sofa_core_bank_rows
#print axioms ambidextrous_sofa_core_area_rows
#print axioms ambidextrous_sofa_active_area_rows
#print axioms ambidextrous_sofa_case_body
#print axioms ambidextrous_sofa_six_supporting_planes
#print axioms ambidextrous_sofa_certificate_branches
#print axioms ambidextrous_sofa_integer_checks
#print axioms ambidextrous_sofa_finite_poses
#print axioms ambidextrous_sofa_reduction
#print axioms ambidextrous_sofa_excluded_case
#print axioms ambidextrous_sofa_remaining_case_count

end AmbidextrousSofa
