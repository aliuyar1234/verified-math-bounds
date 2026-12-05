# Track 134 Lean audit

## Certification status

The Lean kernel accepts the bound 413/250 = 1.652 for every compact connected planar sofa admitting a continuous rigid motion through the sufficiently separated unit-width Z corridor. The public module also proves the same bound on the supremum `C41b`. Both requested independent kernel replays exited 0.

[Corridor](lean/AmbidextrousSofa/Corridor.lean) defines the first hallway by `X ≤ 1 ∧ 0 ≤ Y ∧ (0 ≤ X ∨ Y ≤ 1)`. The second is its central reflection followed by vertical translation. The exclusive entry and exit arms are horizontal. The separation hypothesis quantifies over all rigid placements of the body and forbids simultaneous contact with both exclusive arms. The motion consists of a continuous real angle and a continuous planar translation. Only the initial angle is prescribed. Every intermediate placement lies in the corridor.

## Public statements

[Verify.lean](lean/AmbidextrousSofa/Verify.lean) contains these declarations in the namespace `AmbidextrousSofa`, with `Set`, `unitInterval` and `MeasureTheory` open.

```lean
theorem ambidextrous_sofa_reduction {S : Set Plane} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion)
    (area : ENNReal.ofReal (16499 / 10000 : ℝ) ≤ volume S) :
    (∃ (m e : Fin 8) (u v : I), OrientationCase motion S gap m e u v ∧
      excludedPair (m,e) = false) ∧
    ∃ a d : ℝ, Prod.fst '' S = Icc a (a+d) ∧ 16499/10000 ≤ d ∧ d < 5 ∧
      1/d ∈ Icc (1/5 : ℝ) (61/100)

theorem ambidextrous_sofa_excluded_case {S : Set Plane} {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) {m e : Fin 8} {u v : I}
    (hcase : OrientationCase motion S gap m e u v) (excluded : excludedPair (m,e) = true) :
    volume S < ENNReal.ofReal (16499/10000 : ℝ)

theorem ambidextrous_sofa_remaining_case_count :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => !excludedPair p).card = 27

theorem ambidextrous_sofa_finite_poses {S : Set Plane} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion)
    (area : ENNReal.ofReal (16499/10000 : ℝ) ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (m,e) = false ∧
      FinitePoses S s m e z

theorem ambidextrous_sofa_integer_checks :
    (IntegerChecks.groups.map List.length).sum = 9266 ∧
    IntegerChecks.groups.all (fun rs => rs.all (fun r => r.passes IntegerChecks.rows)) = true

theorem ambidextrous_sofa_case_body {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {a : Motion} (move : AdmitsMotion S g a)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (m,e)=false ∧ CaseBody S s m e z

theorem ambidextrous_sofa_six_supporting_planes (k : Fin 6) (b c : Fin 44 → ℝ) :
    (Ordered.coefficientsAt k).constant.val+(∑ i, (((Ordered.coefficientsAt k).left i).val*b i+
      ((Ordered.coefficientsAt k).right i).val*c i)) ≤
    Ordered.totalEnergy (fun i => (Schedule.si (Ordered.retainedIndex i):ℝ)/Schedule.co (Ordered.retainedIndex i))
      (fun i => (Schedule.co (Ordered.retainedIndex i):ℝ)/Schedule.si (Ordered.retainedIndex i))
      b c (Ordered.intervalAt k).1 (Ordered.intervalAt k).2

theorem ambidextrous_sofa_certificate_branches :
    IntegerChecks.roots.length=61 ∧
    (IntegerChecks.roots.map (fun p => p.2.size.1)).sum=110 ∧
    IntegerChecks.roots.foldlM (fun k p => p.2.scan k) 0=some 9266

theorem ambidextrous_sofa_active_area_rows {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) (i : Fin 45) (level : Nat) :
    let a := Radix.verifiedAreaIndex i
    let grid : Radix.Grid := ⟨level,a.cells⟩
    let d := 1+2*a.cells+2*(meshAngles grid m e).length+(endColumns b).length
    (IntegerChecks.rows.get a.row).holds (fun j : Fin d => 100000*column b grid j.val)

theorem ambidextrous_sofa_core_area_rows {S s m e z T} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : T*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      let used := ps.map (restrictedPose ps)
      2*coreTangent k ps z+2*outsideIntegral used (Ordered.intervalAt k).1 (Ordered.intervalAt k).2+
      2*J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))-2-z ≤
        V (2*Ordered.D coreSlope coreCot coreF coreG-T) z
          (Ordered.edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG)

theorem ambidextrous_sofa_core_bank_rows {S s m e z} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : (413/250:ℝ)*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      (IntegerChecks.rows.get (Radix.areaBankIndex k)).holds (fun i : Fin 177 => 1000000*coreColumn ps z i.val)

theorem ambidextrous_sofa_four_core_cases {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {a : Motion} (move : AdmitsMotion S g a)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), m.val≤1 ∧ e.val≤1 ∧ CaseBody S s m e z

theorem ambidextrous_sofa_le_413_div_250 {S : Set (ℝ × ℝ)} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) :
    MeasureTheory.volume S ≤ ENNReal.ofReal (413 / 250 : ℝ)

theorem ambidextrous_sofa_le_real {S : Set (ℝ × ℝ)} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) :
    (MeasureTheory.volume S).toReal ≤ (413 / 250 : ℝ)

noncomputable def C41b : ENNReal :=
  sSup {a | ∃ (S : Set (ℝ × ℝ)) (gap : ℝ) (motion : Motion),
    IsCompact S ∧ IsConnected S ∧ AdmitsMotion S gap motion ∧ a=MeasureTheory.volume S}

theorem C41b_le_413_div_250 : C41b ≤ ENNReal.ofReal (413 / 250 : ℝ)
```

## What Lean proves

| R2 section | Modules and coverage |
|---|---|
| 1 | [Corridor](lean/AmbidextrousSofa/Corridor.lean), [Barrier](lean/AmbidextrousSofa/Barrier.lean), [Strips](lean/AmbidextrousSofa/Strips.lean), [Schedule](lean/AmbidextrousSofa/Schedule.lean), [OrientationCases](lean/AmbidextrousSofa/OrientationCases.lean), and [Width](lean/AmbidextrousSofa/Width.lean) establish the two closed-cover handoffs, the √2 barriers, exact strip area, all rational angle cases and the reciprocal-width interval. The width proof uses connectedness to find a point in the elbow square at inclination 17. |
| 1–2 | [CrossStrips](lean/AmbidextrousSofa/CrossStrips.lean) proves the area estimate for two arbitrary strip normals using the absolute determinant. Applying it to the middle and exit placements excludes exactly 37 case pairs. [Normalize](lean/AmbidextrousSofa/Normalize.lean) proves the area scaling and the two transformed hallway placements. |
| 2 | [Supports](lean/AmbidextrousSofa/Supports.lean), [Walls](lean/AmbidextrousSofa/Walls.lean), [Slices](lean/AmbidextrousSofa/Slices.lean), [DeficitIntegral](lean/AmbidextrousSofa/DeficitIntegral.lean), and [Hinge](lean/AmbidextrousSofa/Hinge.lean) prove the tightened wall inequalities, support properties, measurability of compact-body slice extrema, the integrated and equal-cell deficit bounds, and the hinge formula and secant bound. |
| 3 | [TurnSeparation](lean/AmbidextrousSofa/TurnSeparation.lean) bounds the two turn losses on the three subintervals. [RestrictedSupports](lean/AmbidextrousSofa/RestrictedSupports.lean) proves that tightening the quarter supports preserves each exterior envelope and can decrease the interior loss. [QuarterEnergy](lean/AmbidextrousSofa/QuarterEnergy.lean) relates the actual quarter integral to the Huber prefix and the discrete edge energy on its physical support graph. [MirrorLoss](lean/AmbidextrousSofa/MirrorLoss.lean) proves invariance under horizontal reflection. [CoreSelection](lean/AmbidextrousSofa/CoreSelection.lean) selects one of the two physical turns, with all 44 retained angles and the required sign of the endpoint-support difference. |
| 4 | [JointConvex](lean/AmbidextrousSofa/JointConvex.lean), [LocalPlane](lean/AmbidextrousSofa/LocalPlane.lean), and [AffinePlane](lean/AmbidextrousSofa/AffinePlane.lean) prove joint convexity and the global affine support for every maximizing partition. The proof moves coincident cuts together, deletes zero-length labels, and pays for peak movement with the discrete edge energy. It admits boundary peaks and arbitrary ties. [Bellman](lean/AmbidextrousSofa/Bellman.lean) bounds every maximizing path by a potential at each label. [SixPlanes](lean/AmbidextrousSofa/SixPlanes.lean) checks six concrete maximizing paths, their rational offsets, all 528 rational gradient coefficients, their original 44 inclinations and their six integration intervals. |
| 5 | [Auxiliary](lean/AmbidextrousSofa/Auxiliary.lean) proves the V and J bounds with explicit hypotheses, the square identity, the scalar upper bounds and the algebra converting a valid supporting plane to an area row. |
| 6 | [Rounding](lean/AmbidextrousSofa/Rounding.lean) proves coefficient-floor and right-side-ceiling soundness for signed and nonnegative variables. [IntegerDual](lean/AmbidextrousSofa/IntegerDual.lean) proves the sparse integer dual estimate for real unknowns. [BoundsTree](lean/AmbidextrousSofa/BoundsTree.lean) proves the elementary contraction and closed-split rules. [Radix](lean/AmbidextrousSofa/Radix.lean) proves soundness of the packed implementation, including recovery of every residual and the connection with sparse input rows. |

[PhysicalStrips](lean/AmbidextrousSofa/PhysicalStrips.lean) and [PhysicalCases](lean/AmbidextrousSofa/PhysicalCases.lean) obtain the two strip slopes and intercepts from the actual motion in the same normalization as the hallway poses. [PhysicalCells](lean/AmbidextrousSofa/PhysicalCells.lean), [PhysicalHinge](lean/AmbidextrousSofa/PhysicalHinge.lean), and [BodyGrid](lean/AmbidextrousSofa/BodyGrid.lean) integrate the tightened walls over arbitrary cells, including the opposite deficit and bracketed hinge. [PhysicalPlane](lean/AmbidextrousSofa/PhysicalPlane.lean) combines any verified affine plane with the central profile and the exterior loss estimate.

[Columns](lean/AmbidextrousSofa/Columns.lean) constructs the actual two-turn model columns, including both strip intercepts and slopes. [RoundedMatrix](lean/AmbidextrousSofa/RoundedMatrix.lean) proves that real row validity is preserved by fixed-point rounding and the numerical row encoding. [ActiveAreaRows](lean/AmbidextrousSofa/ActiveAreaRows.lean) checks exact agreement with every one of the 45 active ordinary slice area rows, then instantiates those rows on the physical columns.

## Numerical certificate

The Python generator reads the supplied proof and exports the selected rounded rows, integer multipliers, boxes, objective constants, expected upper bounds and comparison limits. The numerical Lean declarations use kernel reduction. Regeneration is available through [export_integer_checks.py](lean/scripts/export_integer_checks.py), [export_pilots.py](lean/scripts/export_pilots.py), and [export_terminals.py](lean/scripts/export_terminals.py).

The full numeric input has 9,266 comparisons, of which 110 are terminal and 9,156 are contractions. It contains 1,216,190 nonzero multiplier entries and 20,093 distinct active rows. The packed checker uses 96 bits per signed coordinate. Each check verifies that the sum of absolute contributions stays below 2⁹⁵ before the signed digits are used. The largest observed absolute sum of weighted row coefficient magnitudes used 77 bits. Including the objective, the largest allowance was 80,990,770,778,588,376,929,084, also 77 bits. A separate packed-arithmetic replay in Python agreed with every one of the 9,266 original upper bounds.

The 145 comparison shards import 40 shared row tables through a balanced lookup tree. Six independent chains limit parallel elaboration. Each record retains the case, event index, form, direction, endpoint, variable box, objective and bound. The numerical public statement checks both the total count and the conjunction of all comparisons.

A second implementation accumulates the selected rows in a sparse binary tree indexed by coordinate. All 110 terminal matrices have explicit infeasibility theorems for real assignments, spread over 12 grouped modules and two original pilot modules.

## Pilot measurements

The two pilot modules and their independent checks preceded generation of the full terminal and comparison shards.

| Command or result | Wall time or exact value |
|---|---:|
| `lake build AmbidextrousSofa.Pilots.Partial17 AmbidextrousSofa.Pilots.CoreLeftmost` | 180.49 s |
| `lake env leanchecker AmbidextrousSofa.Pilots.Partial17` | 133.85 s, exit 0 |
| `lake env leanchecker AmbidextrousSofa.Pilots.CoreLeftmost` | 141.97 s, exit 0 |
| Case (1,7), 103 variables and 42 active rows | −148703226440105914350 |
| Leftmost core terminal, 177 variables and 120 active rows | −3071247691563320090000 |

The core pilot starts from the terminal box exported after replay of its ancestor events in Python. Its theorem quantifies over real assignments to that specific rounded system. The separate integer comparison modules also cover the ancestor comparisons.

## From geometry to the exact row bank

The individual case assignment supplies every variable bound, the objective constant, and every row carrying a nonzero multiplier. The three source tables contain 7,835 cell and wall rows, 8,634 support and strip rows, and 5,943 bracket-specific hinge rows. Each event checks its bank-row bit mask and derives its new brackets from the previously proved bounds. All 60 physical case theorems are assembled in [Individuals](lean/AmbidextrousSofa/Individuals.lean).

The shared core uses one physical vector of 177 columns. [CoreWitness](lean/AmbidextrousSofa/CoreWitness.lean) constructs that vector from the cheaper of the two attained turns and the selected horizontal reflection. The vector satisfies all six ordered-area rows, the variable box, the loss bound, and the continuous tent constraints. [CoreOrdinary](lean/AmbidextrousSofa/CoreOrdinary.lean) identifies the quarter and central cell sums with the true integrated loss.

[CoreStatic](lean/AmbidextrousSofa/CoreStatic.lean), [CoreHinge](lean/AmbidextrousSofa/CoreHinge.lean), and [CoreScalar](lean/AmbidextrousSofa/CoreScalar.lean) derive every row used in the core. There are 10,259 row-source records for 10,228 distinct numerical bank rows. The interval initialization covers all 30 form coordinates. [CoreTree](lean/AmbidextrousSofa/CoreTree.lean) applies 187 groups of simultaneous contractions, 49 closed splits and 50 terminal contradictions to the same chosen physical turn. The final theorem combines this contradiction with the 60 proved individual cases.

## Build and independent kernel replay

The final build started with an empty project `.lake/build` and the copied prebuilt dependency cache. It produced one compiled module for each of the 605 project sources. The build log reports no rebuilt dependency modules. All 605 first-party modules are reachable from the library root. Of these, 479 files are in the twelve generated shard directories. The two independent regeneration runs reproduced 202 numerical and 288 geometric, reference, and branch sources byte for byte. Three additional kernel checks rejected a core comparison whose limit was lowered below the computed bound, the same comparison with its expected result increased by one, and the first core event with its allowed row mask cleared.

| Command, run from `134-ambidextrous-moving-sofa/lean` | Wall time | Exit |
|---|---:|---:|
| `LEAN_NUM_THREADS=6 ~/.elan/bin/lake build` | 1,947.92 s | 0, zero warnings |
| `LEAN_NUM_THREADS=4 ~/.elan/bin/lake env leanchecker AmbidextrousSofa.Verify` | 20.48 s | 0 |
| `LEAN_NUM_THREADS=5 ~/.elan/bin/lake env leanchecker AmbidextrousSofa` | 2,684.81 s | 0 |

Lean's independent `leanchecker` invocation replays all declarations in each matching module using the installed Lean kernel. The second target covers the full first-party namespace. The original 235-module engineering checkpoint took 2,449.05 s to build. Its two checker runs took 87.34 s and 4,068.61 s.

The automated source scan found zero whole-word occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `ofReduceBool`, or `trustCompiler` in the 605 project-owned Lean files. The mandated dependency copy contains 9,791 upstream Lean sources. A literal scan including their code, comments, and tests found the requested words in 929 of those files.

All 15 public declarations have `#print axioms` directives in the public module. The build reported the following exact output.

```text
'AmbidextrousSofa.ambidextrous_sofa_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_excluded_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_remaining_case_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_finite_poses' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_integer_checks' depends on axioms: [propext]
'AmbidextrousSofa.ambidextrous_sofa_case_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_six_supporting_planes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_certificate_branches' depends on axioms: [propext, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_active_area_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_core_area_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_core_bank_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_four_core_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_le_413_div_250' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.ambidextrous_sofa_le_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'AmbidextrousSofa.C41b_le_413_div_250' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Running `python3 scripts/audit_project.py` reproduces the source and object checks. It calls Lean's `collectAxioms` on every theorem whose declaring module belongs to the project, including private declarations, and rejects any dependency outside the prescribed three names.

```text
605 project sources and compiled modules, zero forbidden words, 15 public reports.
929 of 9791 upstream dependency sources match the word list.
Checked 26002 first-party theorem declarations. Dependency union [propext, Classical.choice, Quot.sound].
```

The toolchain file and Lake manifest are byte-for-byte copies of the supplied ones. The Mathlib revision is `5ed2965256430c3649e86755f9576b54eca72435`. Its existing package build was copied with APFS copy-on-write. The full-project checker replays first-party modules matching the `AmbidextrousSofa` prefix. The checker uses the installed Lean kernel.

The original verifier independently reported `64 orientation cases, 61 proof roots, 110 terminal boxes, 9266 exact dual checks` on this run. Its exit code was 0 and its wall time was 72.09 seconds.

| Original input | SHA-256 |
|---|---|
| `R2_PROOF.md` | `1f7b12298e029900e2dbdaf6a0c00ae3bbad38f7d26f0ed041faa7139f4217de` |
| `r2_cert.py` | `7a8e663fe667fcbc1c59c23aead14ec592c7ec87c4d77a1c11ba7166abc86b66` |
| `r2_proofs.json.gz` | `6df070646529ed95a5fb20feb8afde2b3b3793009495d41c65c6ac2545cb9252` |
