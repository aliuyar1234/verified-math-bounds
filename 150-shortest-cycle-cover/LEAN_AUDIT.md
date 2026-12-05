# Track 150 Lean audit

## What the proof covers

The Lean development proves inequalities for the length of an actual shortest cover by three even edge sets. Its inputs are finite undirected multigraphs with indexed edges. A loop contributes twice to degree. Theorems take the published mathematical results as explicit arguments. See the [public theorem statements](lean/ShortestCycleCover/MainTheorems.lean) and the [research comparison](R2_REPORT.md).

| Graph and theorem | Bound for the shortest length L | Published inputs |
|---|---|---|
| Minimum degree at least three, including the empty graph, `minimumDegreeThree` | `L ≤ (2347/1467)m − (59/163)b`, where Lean counts the connected components of the input | Edmonds, Jaeger, Song–Zhu Lemma 2.1, Lukoťka’s good-flow and pairing properties |
| Cyclically four-edge-connected bridgeless cubic, `cyclicFour` | `L ≤ (3877/2475)m` | Edmonds and Lukoťka Lemma 19 |
| Any bridgeless graph with at least one edge, `logarithmicSaving` | For `k = 5m − 3L = 3g`, Lean proves `2m ≤ k·2^(4k−6)`, `k ≥ 2` and `m³ < 2^(13k−18)` | Edmonds, Jaeger, Song–Zhu’s unit bound and the two-flow alternative from its proof |
| Bridgeless cubic, including the connected case, `cubicAdditive` | `L ≤ max(14m/9, 212m/135 − 1/3)` | Edmonds and the same Lukoťka good-flow and pairing properties |

The inequalities compare lengths. Historical priority requires a separate literature assessment. Round 2 identifies a 2019 Kompišová–Lukoťka conference announcement claiming a coefficient below 1.589 for minimum degree three. Its announced coefficient is smaller than `2347/1467`. The two explicit numerical comparisons with `8/5` and `47/30` are checked in Lean. [Round 2 literature notes](R2_REPORT.md)

The two intermediate graph bounds are exported as `earRow` and `projectionRow`. For `m ≥ 1` the first gives `L ≤ (29m+n₂)/18 − s/6 − 1/2`. The second gives `L ≤ (212m+88n₂+59s)/135`. Both use the actual degree-two count and degree surplus of the input. [First row](lean/ShortestCycleCover/GeneralRows.lean) · [Second row](lean/ShortestCycleCover/GeneralProjection.lean)

## Verification on 4 December 2026

Lean 4.34.0 for arm64 macOS, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. The package manifest has zero external dependencies. The only external module imports are `Std` and `Lean.Elab.Tactic`. All 92 project proof modules are reachable from the package root. [Toolchain](lean/lean-toolchain) · [Manifest](lean/lake-manifest.json)

| Check from the Lean project directory | Observed result |
|---|---|
| `lake clean`, then `lake build` | Exit 0. Lake reported “Build completed successfully (95 jobs).” Zero warnings and zero errors. [Full clean-build output](lean/.lake/verification/build.txt) |
| `lake env lean Verify.lean` | Exit 0. The output contains 596 distinct theorem names, exactly matching the 596 requested checks. [All commands](lean/Verify.lean) · [Dependency output](lean/.lake/verification/axioms.txt) |
| `lake env leanchecker ShortestCycleCover` | Exit 0. The checker produced no output. |
| Separate `leanchecker` call explicitly naming all 92 proof modules and the package root | Exit 0 for all 93 module names. The checker produced no output. [Machine-readable results](lean/.lake/verification/results.json) |
| Full-directory forbidden-token scan | Zero matches. The scan included ignored and hidden text files below `lean/`, including generated textual build files. `rg` returned exit 1 for an empty match set. |

The dependency output names only `propext`, `Classical.choice` and `Quot.sound`. All four graph-level headline theorems use this standard trio. Twenty-one of the 596 theorems use no logical primitives listed by the command. The source hypotheses for graph theory appear in the theorem types and can be inspected separately from logical dependencies.

The project can be checked locally with the following commands.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Verify.lean
lake env leanchecker ShortestCycleCover
```

The final token check used the following command at the same location.

```sh
rg --hidden --no-ignore -l '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|\baxiom ' .
```

## Published inputs

All of the following are explicit arguments. Kernel dependency reports cover Lean's logical environment. They do not authenticate the mathematical hypotheses given to a theorem.

- **Edmonds.** `Graph.Edmonds` gives a finite positive matching decomposition of a nonnegative rational vector on a loopless graph of even order when all vertex and odd-cut constraints hold. Lean proves the handshake, odd-cut parity, looplessness of a bridgeless cubic graph, uniform vector feasibility, marginal summation and the tight three-cut argument. [Matching](lean/ShortestCycleCover/Matching.lean) · [Published interfaces](lean/ShortestCycleCover/Published.lean)
- **Jaeger.** `Graph.Jaeger` supplies a nowhere-zero two-bit flow when no cut has size one or three. Lean constructs contractions and proves the cut characterization needed to extend a binary flow back across contracted edges. The proof minimizes vertices of odd parity. It applies to forests as well as larger contracted edge sets. [Graph](lean/ShortestCycleCover/Graph.lean) · [Flow lifting](lean/ShortestCycleCover/FlowLift.lean)
- **Song–Zhu.** The general theorem uses `SongZhuSwitch`. Its first field is the unit case of Lemma 2.1. Its second is the switch in that lemma’s proof. Either a flow has no zero on the circuit, or two flows agree on exterior support and the second zero set on the circuit is a strict subset of the first. The proof in the primary text provides exactly these two cases by a longest-segment argument. Lean derives the number of edges that change from the actual degree-two equivalence classes in the graph and its contractions. The earlier conditional route via `SongZhuThreads` and `ThreadDescriptions` remains separately callable. [Primary text](refs/2412.20874v2.txt) · [Switch and restoration](lean/ShortestCycleCover/ThreadSwitch.lean) · [Thread counting](lean/ShortestCycleCover/ThreadClasses.lean) · [Prefix iteration](lean/ShortestCycleCover/LocalLog.lean)
- **Lukoťka.** The cyclically four-edge-connected result can take the printed Lemma 19 directly. The minimum-degree-three and additive cubic exports take `LukotkaPairedFlow`. Its good-flow field records the original zero caps, boundary values and the parity alternative on six-circuits. A nonisolated five-circuit with a zero has its disjoint pair and a missing boundary color as in Properties 3 and 5. Lean derives all the local charges, the Figure 3 mixture and the bonus when an isolated pentagon is selected. All of these statements refer to the unmodified cubic graph and its original factor. [Primary text](refs/1901.10718v1.txt) · [Good flows](lean/ShortestCycleCover/GoodFlow.lean) · [Small circuits](lean/ShortestCycleCover/SmallCircuitAccounts.lean) · [Derivation of the table](lean/ShortestCycleCover/PublishedPairs.lean) · [Additive proof](lean/ShortestCycleCover/AdditiveBound.lean)

`LukotkaFigure` is the derived accounting interface passed internally to the projection proof. For a selected isolated pentagon, the charge table allows one zero even when its actual count is zero. Missing-color groups and six-circuit parity supply the original forest discounts. Earlier auxiliary interfaces, including `LukotkaGood`, `Lukotka17Accounts` and `SongZhuThreads`, allow separate statements about estimates at intermediate stages. The public exports above list their complete assumptions. [Original discounts](lean/ShortestCycleCover/OriginalDiscounts.lean) · [Six-circuit arguments](lean/ShortestCycleCover/PrunedDiscounts.lean)

## Graph constructions

Lean proves that every nonempty even edge set contains a circuit and constructs the entire reverse ear schedule. At each contraction it bounds the decrease in representative vertices. The two covers, short binary lifts, red/green pruning, forest ranks, and six-palette average then imply the first row. For arbitrary degree-two vertices, an auxiliary loop at each such vertex raises its degree to four without changing the original cuts. Projecting the distribution removes those loops. On a degree-two vertex the omission event is precisely the event that a fixed incident edge is absent from the factor. This supplies both expectations under the same distribution. [General factors](lean/ShortestCycleCover/GeneralFactors.lean) · [Ear construction](lean/ShortestCycleCover/GeneralEars.lean) · [Full first row](lean/ShortestCycleCover/OmittedVertices.lean)

The cubic expansion chooses two *half-edges*, which also covers a split loop. Lean proves that an even subgraph using exactly two half-edges exists at every nonisolated vertex of a bridgeless graph. It chooses one moved half-edge inside and one outside this even subgraph. The new edge acquires an even witness and cannot be a bridge. Iteration terminates at the cubic expansion after exactly `2m − 3n` splits for a minimum-degree-three input. Projection preserves every real edge and the even and odd-cut conditions. [Split choice](lean/ShortestCycleCover/SplitChoice.lean) · [Cubic expansion](lean/ShortestCycleCover/CubicExpansion.lean) · [Projected factors](lean/ShortestCycleCover/ProjectedFactors.lean)

Lean constructs the actual two projected covers on the same cubic expansion. A marked pentagon in Cover A is repaired on its remaining real edges. For Cover B, the graph contracts the marked matching edges before pruning. Unaffected singleton and paired groups retain their forest reserves. On a six-circuit, a changed boundary isolates a forest color, and an unchanged boundary retains the parity of the shorter binary lift. A hit group loses at most two expected units per affected non-selected vertex. The graph rank and ownership arguments bound those losses. Lean averages the resulting covers over palettes and matchings, then cancels the surplus using the ear row. [Projected A](lean/ShortestCycleCover/SelectedRepairs.lean) · [Six-circuit alternatives](lean/ShortestCycleCover/PrunedDiscounts.lean) · [Projected B](lean/ShortestCycleCover/ProjectedB.lean) · [Matching average](lean/ShortestCycleCover/MinimumDegreeBound.lean)

The weighted argument attaches a finite list of additional edge copies to an actual cover. Each occurrence charges that edge’s multiplicity. For Cover A the charge is two on a matching edge and at most three on a factor edge. For Cover B the factor-edge charge is at most two, and the six starting palettes give an exterior edge total of twelve. Pruning can lower the exterior charge. Averaging the *same* covers that pay the projection costs gives an additional cost of at most `20/9` per subdivision vertex. [Cover A multiplicities](lean/ShortestCycleCover/SelectedRepairs.lean) · [Cover B multiplicities](lean/ShortestCycleCover/FactorLifts.lean) · [Palette and matching average](lean/ShortestCycleCover/MinimumDegreeBound.lean)

To apply that average to the input graph, Lean smooths an actual degree-two vertex. A nonloop has exactly one surviving incident edge to which it transfers every copy of the removed edge. An isolated loop costs one for each of its copies. The proof preserves the other degrees and bridgelessness, and reconstructs the even edge sets on the original graph. Recursion gives the full second row `135L ≤ 212m + 88n₂ + 59s`. Here `n₂` counts degree-two vertices and `s = Σ max(deg(v)−3,0)`, including when the graph has isolated vertices. [Smoothing](lean/ShortestCycleCover/Smoothing.lean) · [Transfer of even sets](lean/ShortestCycleCover/SmoothingDegree.lean) · [Weighted covers](lean/ShortestCycleCover/SmoothingCover.lean) · [General projection row](lean/ShortestCycleCover/GeneralProjection.lean)

## Exact numerical results

The minimum-degree row weights are `118/163` and `45/163`. They cancel the degree surplus and give the coefficient `2347/1467`. Its gap below `8/5` is exactly `1/7335`. The cubic tilted coefficient lies below `47/30` by exactly `1/4950`. The bounds of ten conflicts and eleven removals per center are accompanied by a general greedy independent-family proof and an incidence-counting proof. The noncenter computation covers every Boolean-valued subset of the five spokes. Lean proves that encoding a subset in five bits recovers that same subset. [Projection arithmetic](lean/ShortestCycleCover/MinDegThree.lean) · [Pentagon weights and Figure 3 vectors](lean/ShortestCycleCover/CubicCyc4.lean) · [Clean centers](lean/ShortestCycleCover/CleanCenters.lean)

For the logarithmic bound, Lean uses the natural number `k = 5m − 3L = 3g`. The implicit inequality is `2m ≤ k·2^(4k−6)`. For positive edge count it implies `k ≥ 2`. Cubing and applying `k³ < 8·2^k` gives `m³ < 2^(13k−18)`. Thus the natural-number exponent equals the requested `39g−18` without rounding. For `m ≥ 2` and `h = ⌊log₂ m⌋`, Lean also gives `h+6 ≤ 4k+⌊log₂(h+1)⌋`. This yields the asymptotic coefficient `1/12`. The simpler strict exponential gives `1/13`. [Integer estimates](lean/ShortestCycleCover/LogSaving.lean) · [Asymptotic estimate](lean/ShortestCycleCover/LogAsymptotic.lean)

The two Figure 3 vectors give equal charges in both rows for every mixing weight. Their values are `212/135` and `47/30`. These certificates concern the stated linear relaxations. The graph-realization question is separate. Round 2 also records an earlier conference announcement below 1.589 for the minimum-degree-three class. [Round 2](R2_REPORT.md)

## Additional graph-level deductions

Lean proves the pentagon double count on the actual graph using both sides of the region formed by the disjoint pentagons. Its interior-edge count counts chords as well if a chord is present. For chordless pentagons every extra edge joins different pentagons. The center proof charges spoiled pentagons to the ends of the offending edges. It then selects a family with disjoint outside neighborhoods. The explicit matching assigns each physical edge one weight and verifies both of its endpoint constraints. [Double count](lean/ShortestCycleCover/PentagonIncidence.lean) · [Selection](lean/ShortestCycleCover/CenterSelection.lean) · [Weights](lean/ShortestCycleCover/PortWeights.lean) · [Spoke sum](lean/ShortestCycleCover/PortCover.lean) · [Unweighted coordinates](lean/ShortestCycleCover/PentagonCoordinates.lean)

Lean also constructs the incidence description from every input in the class. It traces each circuit in edge order, numbers the five distinct pentagon vertices, and rules out triangles and parallel edges near a pentagon using the cut condition. If two nonadjacent spokes had the same outside endpoint, Lean builds a second pentagon sharing a rim edge. This contradicts isolation. Physical edge counts then give the lists of links, outside edges and star incidences. When there are no isolated pentagons, the uniform matching already suffices. [Cyclic cuts](lean/ShortestCycleCover/CyclicCuts.lean) · [Circuit walks](lean/ShortestCycleCover/CircuitWalk.lean) · [Pentagon order](lean/ShortestCycleCover/PentagonRing.lean) · [Distinct outside neighbors](lean/ShortestCycleCover/IsolatedRing.lean) · [Physical counts](lean/ShortestCycleCover/PhysicalCounts.lean) · [Cubic theorem](lean/ShortestCycleCover/CyclicBound.lean)

The earlier `Graph.minimum_degree_pentagon_alternative` identifies where the Round 1 construction alone can fall short. The stronger Round 2 proof now covers those graphs as well. A quotient with exactly one vertex per factor component tracks the marked matching edges. The joint expansion certificate identifies the original edges and the dummy forest in the same graph. [Factor quotient](lean/ShortestCycleCover/FactorQuotient.lean) · [Forest and edge embedding](lean/ShortestCycleCover/ExpansionCore.lean) · [Marked matching edges](lean/ShortestCycleCover/MarkedMatching.lean)

For the logarithmic bound, Lean proves that each proper thread class accounts for at least two incidences at vertices of degree three or higher. Thus the number of classes on a circuit is bounded by the number of such vertices, with the single-class case handled directly. A contracted prefix preserves labels on each remaining class in both switched flows. When three classes remain, a translation eliminates all circuit zeros. Induction on the remaining classes gives the base-two growth bound. The proof repairs every circuit in an even factor and handles a graph with only degree-two vertices separately. Removing isolated vertices preserves cuts, degrees and the lengths of shortest covers in both directions. [Classes](lean/ShortestCycleCover/ThreadClasses.lean) · [Iteration](lean/ShortestCycleCover/LocalLog.lean) · [Isolates](lean/ShortestCycleCover/Isolates.lean) · [General theorem](lean/ShortestCycleCover/WholeLog.lean)

## Finite fixture checks

Both existing Python verifiers exited successfully. Round 1 checked 25 graphs and 210 witnessed factor covers. Round 2 checked 30 graph fixtures, 132 uniform factor cases, 792 projected palette covers, 69 tilted matching cases, 79 weighted-circuit witnesses, and 180 mixed marked-edge palettes. These are finite checks independent of the Lean proof. [Round 1 verifier](verify_r1.py) · [Round 2 verifier](verify_r2.py)

## Declaration index

Each of the 596 public theorems below has an individual dependency check in [Verify.lean](lean/Verify.lean). Expand a module to see the conclusion of each theorem. Follow its name for its hypotheses and proof.

<details>
<summary>MainTheorems · 9 theorems</summary>

- [Ear.mixingIdentity](lean/ShortestCycleCover/MainTheorems.lean#L15) — `(5/6)*(2*m-f/2-u/2)+(1/6)*(m+3*k+d-3+f/2-o/2)+(5*u+o-6*r)/12 = (11/6)*m-(5/6)*f+n/2-d/3-1/2`
- [earRow](lean/ShortestCycleCover/MainTheorems.lean#L19) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(29*(G.m:Rat)+(G.lowCount:Rat))/18-(G.degreeSurplus:Rat)/6-1/2`
- [projectionRow](lean/ShortestCycleCover/MainTheorems.lean#L25) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(212*(G.m:Rat)+88*(G.lowCount:Rat)+59*(G.degreeSurplus:Rat))/135`
- [minimumDegreeThree](lean/ShortestCycleCover/MainTheorems.lean#L32) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(2347/1467)*(G.m:Rat)-(59/163)*(G.componentCount:Rat)`
- [cyclicFour](lean/ShortestCycleCover/MainTheorems.lean#L38) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(3877/2475)*(G.m:Rat)`
- [cubicAdditive](lean/ShortestCycleCover/MainTheorems.lean#L44) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3)`
- [logarithmicSaving](lean/ShortestCycleCover/MainTheorems.lean#L50) — `∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧ 2≤k ∧ 2*G.m≤k*2^(4*k-6) ∧ G.m^3<2^(13*k-18) ∧ (2≤G.m → G.m.log2+6≤4*k+(G.m.log2+1).log2)`
- [logarithmicComparison](lean/ShortestCycleCover/MainTheorems.lean#L59) — `x/42<(x+6)/13 ∧ (1/12 : Rat)=(7/2)*(1/42)`
- [songZhuComparison](lean/ShortestCycleCover/MainTheorems.lean#L62) — `∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧ G.m^3<2^(13*k-18) ∧ G.m<2^(14*k)`

</details>

<details>
<summary>AdditiveBound · 5 theorems</summary>

- [graph_empty_forest](lean/ShortestCycleCover/AdditiveBound.lean#L6) — `G.Forest (fun _ => false)`
- [empty_rep](lean/ShortestCycleCover/AdditiveBound.lean#L11) — `G.activeRep (fun _ => false) v=true`
- [from_empty_core](lean/ShortestCycleCover/AdditiveBound.lean#L15) — `∃ C : H.Cover,C.length=A.length`
- [original_factor_event](lean/ShortestCycleCover/AdditiveBound.lean#L19) — `9*L+18*(decide (0<ns.length)).toNat≤14*H.m+6*ns.length`
- [cubic_additive_bound](lean/ShortestCycleCover/AdditiveBound.lean#L60) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3)`

</details>

<details>
<summary>BaselineProjection · 4 theorems</summary>

- [embedding_sum](lean/ShortestCycleCover/BaselineProjection.lean#L10) — `nsum G.edges (fun i => w (embed i))+nsum (H.edges.filter (outsideImage embed)) w=nsum H.edges w`
- [dummy_baseline](lean/ShortestCycleCover/BaselineProjection.lean#L37) — `let D := outsideImage embed 9*C.length+9*H.size D+3*H.size (fun e => D e && M e) ≤ 14*H.m+6*ps.length`
- [minimum_degree_pentagon_alternative](lean/ShortestCycleCover/BaselineProjection.lean#L70) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (2434/1521)*(G.m:Rat)-62/169 ∧ ((C.length:Rat) ≤ (2347/1467)*(G.m:Rat)-59/163 ∨ ∃ (H : Graph) (_ : Expansion G H (2*G.m-3*G.n)) (ps : List H.Mask), H.Cubic ∧ H.Bridgeless ∧ ps.Nodup ∧ (∀ P, P ∈ ps ↔ H.IsolatedPentagon P) ∧ H.n < 5*ps.length+(2*G.m-3*G.n))`
- [minimum_degree_baseline](lean/ShortestCycleCover/BaselineProjection.lean#L118) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (2434/1521)*(G.m:Rat)-62/169`

</details>

<details>
<summary>CenterSelection · 1 theorem</summary>

- [clean_center_selection](lean/ShortestCycleCover/CenterSelection.lean#L16) — `∃ ys : List P, ys.Sublist ps ∧ (∀ p ∈ ys, ∀ bin ∈ spoiledBuckets ps ports between outer, p ∉ bin) ∧ ys.Pairwise (fun a b => ∀ v ∈ ports a, v ∉ ports b) ∧ ps.length ≤ 2*between.length+4*outer.length+11*ys.length`

</details>

<details>
<summary>CircuitContraction · 4 theorems</summary>

- [degrees_subtract](lean/ShortestCycleCover/CircuitContraction.lean#L6) — `G.degree p v+G.degree (surviving C p) v=G.degree C v`
- [circuit_minimal](lean/ShortestCycleCover/CircuitContraction.lean#L14) — `p=C`
- [circuit_after_contraction](lean/ShortestCycleCover/CircuitContraction.lean#L49) — `(G.collapse R).Circuit (surviving C R)`
- [repairable_of_internal](lean/ShortestCycleCover/CircuitContraction.lean#L69) — `G.Repairable D p`

</details>

<details>
<summary>CircuitExistence · 6 theorems</summary>

- [trim_degree](lean/ShortestCycleCover/CircuitExistence.lean#L11) — `(G.trim P).degree f v.castSucc=G.degree (fun e => P e && f e) v`
- [trim_brdg](lean/ShortestCycleCover/CircuitExistence.lean#L19) — `(G.trim P).Bridgeless`
- [size_mono](lean/ShortestCycleCover/CircuitExistence.lean#L28) — `G.size p ≤ G.size q`
- [size_positive_iff](lean/ShortestCycleCover/CircuitExistence.lean#L33) — `0<G.size f ↔ ∃ e, f e=true`
- [minimal_even](lean/ShortestCycleCover/CircuitExistence.lean#L42) — `∃ P : G.Mask, Submask P F ∧ G.Even P ∧ 0<G.size P ∧ ∀ p : G.Mask, Submask p P → G.Even p → 0<G.size p → p=P`
- [circuit_in_even](lean/ShortestCycleCover/CircuitExistence.lean#L61) — `∃ P : G.Mask, Submask P F ∧ G.Circuit P`

</details>

<details>
<summary>CircuitWalk · 4 theorems</summary>

- [edge_list_size](lean/ShortestCycleCover/CircuitWalk.lean#L15) — `G.size (edgeListMask es)=es.length`
- [EdgeWalk.boundary](lean/ShortestCycleCover/CircuitWalk.lean#L20) — `G.boundary (edgeListMask es) v=(decide (a=v) ^^ decide (b=v))`
- [grow_circuit_walk](lean/ShortestCycleCover/CircuitWalk.lean#L36) — `∃ qs : List G.Edge, G.EdgeWalk b b qs ∧ qs.Nodup ∧ edgeListMask qs=C`
- [circuit_walk](lean/ShortestCycleCover/CircuitWalk.lean#L77) — `∃ a es, G.EdgeWalk a a es ∧ es.Nodup ∧ edgeListMask es=C ∧ es.length=G.size C`

</details>

<details>
<summary>CleanCenters · 2 theorems</summary>

- [witness_count](lean/ShortestCycleCover/CleanCenters.lean#L7) — `items.length ≤ nsum bins List.length`
- [incidence_centers](lean/ShortestCycleCover/CleanCenters.lean#L30) — `∃ ys : List P, ys.Sublist clean ∧ ys.Pairwise (fun a b => ∀ v ∈ ports a, v ∉ ports b) ∧ clean.length ≤ 11*ys.length`

</details>

<details>
<summary>ColorLosses · 7 theorems</summary>

- [pruned_subcolor](lean/ShortestCycleCover/ColorLosses.lean#L10) — `Submask (colorEdges t a) (colorEdges q a)`
- [removed_even](lean/ShortestCycleCover/ColorLosses.lean#L17) — `G.Even (removedColor q t a)`
- [color_degree_split](lean/ShortestCycleCover/ColorLosses.lean#L32) — `G.degree (colorEdges t a) v+G.degree (removedColor q t a) v=G.degree (colorEdges q a) v`
- [six_color_loss](lean/ShortestCycleCover/ColorLosses.lean#L41) — `G.degree (colorEdges t redColor) v=0 ∨ G.degree (colorEdges t greenColor) v=0`
- [restrict_to_circuit](lean/ShortestCycleCover/ColorLosses.lean#L63) — `G.Even (fun e => C e && f e)`
- [unchanged_six_parity](lean/ShortestCycleCover/ColorLosses.lean#L87) — `usedOn C g%2=0`
- [original_six_bit](lean/ShortestCycleCover/ColorLosses.lean#L111) — `usedOn C (palette q i).snd%2=0`

</details>

<details>
<summary>ComponentOffset · 4 theorems</summary>

- [component_forest](lean/ShortestCycleCover/ComponentOffset.lean#L8) — `(G.collapse F).size R+G.componentCount≤(G.representatives F).length`
- [ear_component_cost](lean/ShortestCycleCover/ComponentOffset.lean#L24) — `6*C.length+5*G.size F+3*G.componentCount≤11*G.m+3*G.n`
- [component_ear_row](lean/ShortestCycleCover/ComponentOffset.lean#L59) — `(C.length:Rat)≤29*(G.m:Rat)/18-(2*(G.m:Rat)-3*(G.n:Rat))/6-(G.componentCount:Rat)/2`
- [minimum_degree_components](lean/ShortestCycleCover/ComponentOffset.lean#L75) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(2347/1467)*(G.m:Rat)-(59/163)*(G.componentCount:Rat)`

</details>

<details>
<summary>Components · 17 theorems</summary>

- [nsum_const](lean/ShortestCycleCover/Components.lean#L6) — `nsum xs (fun _ => c) = c*xs.length`
- [nsum_mono](lean/ShortestCycleCover/Components.lean#L11) — `nsum xs f ≤ nsum xs g`
- [min_exists](lean/ShortestCycleCover/Components.lean#L18) — `∃ k, P k ∧ ∀ j, P j → k ≤ j`
- [shortest_exists](lean/ShortestCycleCover/Components.lean#L31) — `∃ C : G.Cover, IsShortest C`
- [cover_lower](lean/ShortestCycleCover/Components.lean#L35) — `G.m ≤ C.length`
- [parity_count](lean/ShortestCycleCover/Components.lean#L44) — `(parity xs f).toNat = nsum xs (fun a => (f a).toNat)%2`
- [degree_parity](lean/ShortestCycleCover/Components.lean#L52) — `G.degree F v%2 = (parity G.edges (fun e => F e && G.endParity v e)).toNat`
- [even_iff_degree](lean/ShortestCycleCover/Components.lean#L65) — `G.Even F ↔ ∀ v, G.degree F v % 2=0`
- [even_empty](lean/ShortestCycleCover/Components.lean#L71) — `G.Even (fun _ => false)`
- [even_graph_length](lean/ShortestCycleCover/Components.lean#L76) — `∃ C : G.Cover, C.length=G.m ∧ IsShortest C`
- [circuit_log_bound](lean/ShortestCycleCover/Components.lean#L84) — `∃ C : G.Cover, IsShortest C ∧ C.length=G.m ∧ G.m^3 < 2^(13*(5*G.m-3*C.length)-18)`
- [split_sum](lean/ShortestCycleCover/Components.lean#L101) — `nsum (List.finRange (m+n)) f = nsum (List.finRange m) (fun i => f (i.castAdd n)) + nsum (List.finRange n) (fun j => f (j.natAdd m))`
- [union_degrees](lean/ShortestCycleCover/Components.lean#L109) — `(∀ v, (union G H).degree F (v.castAdd H.n) = G.degree (fun e => F (e.castAdd H.m)) v) ∧ (∀ v, (union G H).degree F (v.natAdd G.n) = H.degree (fun e => F (e.natAdd G.m)) v)`
- [union_even](lean/ShortestCycleCover/Components.lean#L126) — `(union G H).Even F ↔ G.Even (fun e => F (e.castAdd H.m)) ∧ H.Even (fun e => F (e.natAdd G.m))`
- [restriction_lengths](lean/ShortestCycleCover/Components.lean#L161) — `C.length=(restrictLeft C).length+(restrictRight C).length`
- [union_length](lean/ShortestCycleCover/Components.lean#L164) — `(unionCover A B).length=A.length+B.length`
- [union_shortest](lean/ShortestCycleCover/Components.lean#L168) — `IsShortest (unionCover A B)`

</details>

<details>
<summary>ConnectedCubic · 5 theorems</summary>

- [ForestAccount.extra](lean/ShortestCycleCover/ConnectedCubic.lean#L14) — `Q.size f.edges+f.slots+1 ≤ (Q.vertices.filter active).length`
- [ForestAccount.base](lean/ShortestCycleCover/ConnectedCubic.lean#L26) — `Q.size f.edges+f.slots ≤ (Q.vertices.filter active).length`
- [isolated_ineligible](lean/ShortestCycleCover/ConnectedCubic.lean#L51) — `¬G.ReserveType P`
- [discharge_event](lean/ShortestCycleCover/ConnectedCubic.lean#L84) — `(s.cover.length:Rat) ≤ s.table-3*indicator (decide (0<ps.length))`
- [cubic_additive_from_accounts](lean/ShortestCycleCover/ConnectedCubic.lean#L110) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3)`

</details>

<details>
<summary>CubicCyc4 · 17 theorems</summary>

- [incidence](lean/ShortestCycleCover/CubicCyc4.lean#L6) — `20*p+2*b=3*n+2*a`
- [clean_count](lean/ShortestCycleCover/CubicCyc4.lean#L9) — `p ≤ clean+2*a+4*b`
- [greedy](lean/ShortestCycleCover/CubicCyc4.lean#L16) — `∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (fun a b => conflicts a b = false) ∧ xs.length ≤ (bound+1)*ys.length`
- [center_bound](lean/ShortestCycleCover/CubicCyc4.lean#L50) — `p ≤ 11*t+2*a+4*b`
- [noncenter_weights](lean/ShortestCycleCover/CubicCyc4.lean#L68) — `∀ (mask : Fin 32) (v : Fin 5), noncenterSpoke mask v + noncenterRim mask v + noncenterRim mask (prev v) = 15 ∧ 3 ≤ noncenterRim mask v ∧ 3 ≤ noncenterSpoke mask v`
- [maskOf_exact](lean/ShortestCycleCover/CubicCyc4.lean#L77) — `dropAt (maskOf f) v=f v`
- [all_spoke_subsets](lean/ShortestCycleCover/CubicCyc4.lean#L84) — `(if f v then (3:Int) else 5)+noncenterRim (maskOf f) v+noncenterRim (maskOf f) (prev v)=15 ∧ 3 ≤ noncenterRim (maskOf f) v`
- [center_weights](lean/ShortestCycleCover/CubicCyc4.lean#L90) — `∀ v : Fin 5, centerSpoke v + centerRim v + centerRim (prev v) = 15 ∧ 3 ≤ centerSpoke v ∧ 3 ≤ centerRim v`
- [outside_weights](lean/ShortestCycleCover/CubicCyc4.lean#L94) — `let w : Int := if raised then 9 else 5 let x : Int := if raised then 3 else 5 w + x + x = 15 ∧ 3 ≤ x ∧ 3 ≤ w`
- [center_difference](lean/ShortestCycleCover/CubicCyc4.lean#L99) — `let sum : Rat := ((List.finRange 5).map centerSpoke).sum let smallest : Rat := centerSpoke 0 (sum/15-1)/4 - smallest/15 = 1/30`
- [selected_probability](lean/ShortestCycleCover/CubicCyc4.lean#L108) — `five ≤ 1/6 ∧ 1/6-five=three/2`
- [pentagon_mean](lean/ShortestCycleCover/CubicCyc4.lean#L112) — `μ ≤ (27/1100)*n-(73*a+7*b)/1650`
- [cyclic_coefficient](lean/ShortestCycleCover/CubicCyc4.lean#L117) — `L ≤ (3877/2475)*m`
- [below_forty_seven_thirtieths](lean/ShortestCycleCover/CubicCyc4.lean#L122) — `(47/30 : Rat)-3877/2475=1/4950 ∧ (3877/2475 : Rat)<47/30`
- [connected_additive](lean/ShortestCycleCover/CubicCyc4.lean#L125) — `L ≤ max (14*m/9) (212*m/135-1/3)`
- [fig3_unrestricted](lean/ShortestCycleCover/CubicCyc4.lean#L141) — `fig3V 3 1 11 = 90 ∧ 3 = fig3V 3 1 11/30 ∧ fig3A 3 1 11 = 212 ∧ fig3B 3 1 11 = 212 ∧ (w*fig3A 3 1 11+(1-w)*fig3B 3 1 11)/(3*fig3V 3 1 11/2)=212/135`
- [fig3_cyclic](lean/ShortestCycleCover/CubicCyc4.lean#L147) — `fig3V 3 1 16 = 120 ∧ 3 = fig3V 3 1 16/40 ∧ fig3A 3 1 16 = 282 ∧ fig3B 3 1 16 = 282 ∧ (w*fig3A 3 1 16+(1-w)*fig3B 3 1 16)/(3*fig3V 3 1 16/2)=47/30`

</details>

<details>
<summary>CubicExpansion · 7 theorems</summary>

- [whole_handshake](lean/ShortestCycleCover/CubicExpansion.lean#L7) — `nsum G.vertices G.wholeDegree=2*G.m`
- [Split.old_degrees](lean/ShortestCycleCover/CubicExpansion.lean#L16) — `s.graph.wholeDegree v.castSucc + (if v=s.vertex then s.moved (fun _ => true) else 0) = G.wholeDegree v + (if v=s.vertex then 1 else 0)`
- [Split.project_even](lean/ShortestCycleCover/CubicExpansion.lean#L46) — `G.Even (fun i => g i.castSucc)`
- [Split.extend_forest](lean/ShortestCycleCover/CubicExpansion.lean#L58) — `s.graph.Forest (splitLabels s D true)`
- [Expansion.counts](lean/ShortestCycleCover/CubicExpansion.lean#L74) — `H.m=G.m+k ∧ H.n=G.n+k`
- [Expansion.dummy_forest](lean/ShortestCycleCover/CubicExpansion.lean#L81) — `∃ D : H.Mask, H.Forest D ∧ H.size D=G.size start+k`
- [cubic_expansion](lean/ShortestCycleCover/CubicExpansion.lean#L94) — `∃ H : Graph, Expansion G H (2*G.m-3*G.n) ∧ H.Cubic ∧ H.Bridgeless`

</details>

<details>
<summary>CyclicBound · 1 theorem</summary>

- [cyclic_four_bound](lean/ShortestCycleCover/CyclicBound.lean#L38) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat)`

</details>

<details>
<summary>CyclicCuts · 7 theorems</summary>

- [complement_cut](lean/ShortestCycleCover/CyclicCuts.lean#L12) — `G.cut (fun v => !S v)=G.cut S`
- [vertex_partition](lean/ShortestCycleCover/CyclicCuts.lean#L16) — `(G.vertices.filter S).length+(G.vertices.filter (fun v => !S v)).length=G.n`
- [forest_side_small](lean/ShortestCycleCover/CyclicCuts.lean#L22) — `(G.vertices.filter S).length ≤ 1`
- [small_cut_sides](lean/ShortestCycleCover/CyclicCuts.lean#L33) — `(G.vertices.filter S).length ≤ 1 ∨ (G.vertices.filter (fun v => !S v)).length ≤ 1`
- [singleton_shore](lean/ShortestCycleCover/CyclicCuts.lean#L40) — `∃ v, G.cut S=G.endParity v`
- [cyclic_trivial_three](lean/ShortestCycleCover/CyclicCuts.lean#L55) — `G.TrivialThreeCuts`
- [short_edge_list](lean/ShortestCycleCover/CyclicCuts.lean#L66) — `es.length<vs.length`

</details>

<details>
<summary>EarCover · 8 theorems</summary>

- [ear_count](lean/ShortestCycleCover/EarCover.lean#L6) — `ls.sum = (ls.map (· - 1)).sum + ls.length`
- [ear_identity](lean/ShortestCycleCover/EarCover.lean#L15) — `(ls.length : Int) = (ls.sum : Int) - (n - (d : Int)) + k`
- [residue_bound](lean/ShortestCycleCover/EarCover.lean#L23) — `6 ≤ 5 * residue l + l%2`
- [sum_residues](lean/ShortestCycleCover/EarCover.lean#L26) — `6 * ls.length ≤ 5 * (ls.map residue).sum + (ls.map (· % 2)).sum`
- [rounding](lean/ShortestCycleCover/EarCover.lean#L35) — `4 * (ls.map (fun l => (l-1)/4)).sum + (ls.map residue).sum = ls.sum ∧ 2 * (ls.map (· / 2)).sum + (ls.map (· % 2)).sum = ls.sum`
- [combine](lean/ShortestCycleCover/EarCover.lean#L47) — `L ≤ (11/6)*m + (-5/6)*f + (1/2)*n + (-1/3)*d - 1/2`
- [combine_ears](lean/ShortestCycleCover/EarCover.lean#L52) — `(L : Rat) ≤ (11/6)*m + (-5/6)*ls.sum + (1/2)*n + (-1/3)*d - 1/2`
- [matching_average](lean/ShortestCycleCover/EarCover.lean#L67) — `L ≤ (29*m+n₂)/18-s/6-1/2`

</details>

<details>
<summary>EarFlows · 10 theorems</summary>

- [sizes_disjoint](lean/ShortestCycleCover/EarFlows.lean#L20) — `G.size (unionMask a b)=G.size a+G.size b`
- [EarSchedule.total_length](lean/ShortestCycleCover/EarFlows.lean#L26) — `G.size (earUnion ears) = (ears.map G.size).sum`
- [zeros_of_support](lean/ShortestCycleCover/EarFlows.lean#L32) — `zeros C q=zeros D t`
- [zeros_local](lean/ShortestCycleCover/EarFlows.lean#L44) — `zeros C q=zeros C t`
- [ear_zero_split](lean/ShortestCycleCover/EarFlows.lean#L48) — `zeros (unionMask C R) q=zeros C q+zeros R q`
- [EarSchedule.repair](lean/ShortestCycleCover/EarFlows.lean#L56) — `∃ t : G.Flow, sameOutside (earUnion ears) q t ∧ zeros (earUnion ears) t ≤ (ears.map (fun C => (G.size C-1)/4)).sum`
- [complementary_usage](lean/ShortestCycleCover/EarFlows.lean#L87) — `usedOn C f + usedOn C (fun e => f e ^^ C e) = G.size C`
- [EarSchedule.short_lift](lean/ShortestCycleCover/EarFlows.lean#L94) — `∃ g : G.Mask, G.Even g ∧ (∀ e, earUnion ears e=false → g e=f e) ∧ usedOn (earUnion ears) g ≤ (ears.map (fun C => G.size C/2)).sum`
- [coverA_length](lean/ShortestCycleCover/EarFlows.lean#L128) — `(coverA F ef q ext).length + G.size F = 2*G.m+2*zeros F q`
- [EarSchedule.first_cover](lean/ShortestCycleCover/EarFlows.lean#L139) — `∃ C : G.Cover, C.length+(ears.map G.size).sum ≤ 2*G.m+2*(ears.map (fun e => (G.size e-1)/4)).sum`

</details>

<details>
<summary>EarRank · 4 theorems</summary>

- [finite_injection](lean/ShortestCycleCover/EarRank.lean#L7) — `xs.length ≤ ys.length`
- [rep_congr](lean/ShortestCycleCover/EarRank.lean#L33) — `G.representative R a=G.representative R b`
- [rep_coarsen](lean/ShortestCycleCover/EarRank.lean#L37) — `G.representative J (G.representative R v)=G.representative J v`
- [ear_rank_change](lean/ShortestCycleCover/EarRank.lean#L42) — `(G.representatives (unionMask C R)).length + (G.size C-1) ≤ (G.representatives R).length`

</details>

<details>
<summary>Expansion · 5 theorems</summary>

- [Split.cross_old](lean/ShortestCycleCover/Expansion.lean#L24) — `s.graph.cut S e.castSucc=G.cut (fun v => S v.castSucc) e`
- [Split.crossing_old](lean/ShortestCycleCover/Expansion.lean#L34) — `s.graph.crossing (splitLabels s f b) S=G.crossing f (fun v => S v.castSucc)`
- [Split.new_degree](lean/ShortestCycleCover/Expansion.lean#L44) — `s.graph.degree g (Fin.last G.n)=s.moved (fun e => g e.castSucc)+(g (Fin.last G.m)).toNat`
- [Split.even_witness](lean/ShortestCycleCover/Expansion.lean#L59) — `∃ t : s.graph.Mask, s.graph.Even t ∧ t (Fin.last G.m)=true`
- [Split.bridgeless](lean/ShortestCycleCover/Expansion.lean#L75) — `s.graph.Bridgeless`

</details>

<details>
<summary>ExpansionCore · 7 theorems</summary>

- [Expansion.forest_embedding](lean/ShortestCycleCover/ExpansionCore.lean#L7) — `∃ (embed : G.Edge → H.Edge) (D : H.Mask), (∀ i j, embed i=embed j → i=j) ∧ (∀ f, H.Even f → G.Even (fun i => f (embed i))) ∧ H.Forest D ∧ (∀ i, D (embed i)=start i) ∧ (∀ e, D e=false → ∃ i, embed i=e) ∧ H.size D=G.size start+k`
- [real_get](lean/ShortestCycleCover/ExpansionCore.lean#L34) — `(H.realEdges D).get (H.realIndex D e off)=e`
- [real_off](lean/ShortestCycleCover/ExpansionCore.lean#L37) — `D ((H.realEdges D).get i)=false`
- [real_index_get](lean/ShortestCycleCover/ExpansionCore.lean#L41) — `H.realIndex D ((H.realEdges D).get i) (H.real_off D i)=i`
- [extend_real_even](lean/ShortestCycleCover/ExpansionCore.lean#L49) — `(H.collapse D).Even (H.extendReal D a)`
- [lift_core_bits](lean/ShortestCycleCover/ExpansionCore.lean#L67) — `∃ g : H.Mask, H.Even g ∧ ∀ e (off : D e=false), g e=a (H.realIndex D e off)`
- [core_cover_on_original](lean/ShortestCycleCover/ExpansionCore.lean#L72) — `∃ C : G.Cover, C.length=A.length ∧ ∀ i, C.multiplicity i=A.multiplicity (H.realIndex D (embed i) (off i))`

</details>

<details>
<summary>FactorBounds · 8 theorems</summary>

- [EarSchedule.positive](lean/ShortestCycleCover/FactorBounds.lean#L6) — `∀ l ∈ ears.map G.size, 1 ≤ l`
- [EarFactor.count](lean/ShortestCycleCover/FactorBounds.lean#L32) — `G.n=s.omitted+s.roots.length+((s.ears.map G.size).map (· - 1)).sum`
- [EarFactor.pointwise](lean/ShortestCycleCover/FactorBounds.lean#L37) — `(C.length:Rat) ≤ (11/6)*G.m+(-5/6)*s.factorSize+(1/2)*G.n+(-1/3)*s.omitted-1/2`
- [ear_factor_bound](lean/ShortestCycleCover/FactorBounds.lean#L48) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (29*(G.m:Rat)+n₂)/18-s/6-1/2`
- [DisjointCircuits.size](lean/ShortestCycleCover/FactorBounds.lean#L70) — `G.size (earUnion (cs.map ThreadCircuit.mask)) = nsum cs (fun c => G.size c.mask)`
- [DisjointCircuits.even](lean/ShortestCycleCover/FactorBounds.lean#L78) — `G.Even (earUnion (cs.map ThreadCircuit.mask))`
- [DisjointCircuits.repair](lean/ShortestCycleCover/FactorBounds.lean#L89) — `let F := earUnion (cs.map ThreadCircuit.mask) ∃ t : G.Flow, sameOutside F q t ∧ 4*zeros F t*LogSaving.K v+G.size F ≤ G.size F*LogSaving.K v`
- [graph_thread_cover](lean/ShortestCycleCover/FactorBounds.lean#L128) — `∃ C : G.Cover, IsShortest C ∧ 3*C.length ≤ 5*G.m ∧ G.m ≤ (5*G.m-3*C.length)*LogSaving.K v`

</details>

<details>
<summary>FactorLifts · 5 theorems</summary>

- [FactorQuotient.each_edge](lean/ShortestCycleCover/FactorLifts.lean#L6) — `nsum (List.finRange z.n) (fun i => (z.part i e).toNat)=(F e).toNat`
- [FactorQuotient.part_costs](lean/ShortestCycleCover/FactorLifts.lean#L15) — `nsum (List.finRange z.n) (fun i => usedOn (z.part i) W)=usedOn F W`
- [FactorQuotient.union_even](lean/ShortestCycleCover/FactorLifts.lean#L24) — `H.Even (z.unionParts pick)`
- [FactorQuotient.short_bits](lean/ShortestCycleCover/FactorLifts.lean#L39) — `∃ W : H.Mask, H.Even W ∧ (∀ e, F e=false → W e=g e) ∧ ∀ i, 2*usedOn (z.part i) W≤H.size (z.part i) ∧ (usedOn (z.part i) W=usedOn (z.part i) g ∨ usedOn (z.part i) W+usedOn (z.part i) g=H.size (z.part i))`
- [FactorQuotient.merged_lift](lean/ShortestCycleCover/FactorLifts.lean#L80) — `Nonempty (MergedLift z D T q)`

</details>

<details>
<summary>FactorQuotient · 7 theorems</summary>

- [factor_quotient_with_order](lean/ShortestCycleCover/FactorQuotient.lean#L14) — `∃ z : FactorQuotient H F, z.n=(H.representatives F).length`
- [factor_quotient](lean/ShortestCycleCover/FactorQuotient.lean#L34) — `Nonempty (FactorQuotient H F)`
- [FactorQuotient.part_degree](lean/ShortestCycleCover/FactorQuotient.lean#L43) — `H.degree (z.part i) v=if z.atVertex v=i then H.degree F v else 0`
- [FactorQuotient.circuit](lean/ShortestCycleCover/FactorQuotient.lean#L66) — `H.Circuit (z.part i)`
- [FactorQuotient.identify](lean/ShortestCycleCover/FactorQuotient.lean#L88) — `∃ i, P=z.part i`
- [FactorQuotient.project](lean/ShortestCycleCover/FactorQuotient.lean#L105) — `z.graph.Even g`
- [FactorQuotient.lift](lean/ShortestCycleCover/FactorQuotient.lean#L110) — `∃ h : H.Mask, H.Even h ∧ ∀ e, F e=false → h e=g e`

</details>

<details>
<summary>FiveCycle · 4 theorems</summary>

- [Across.incidences](lean/ShortestCycleCover/FiveCycle.lean#L6) — `G.incidences v e=(decide (a=v)).toNat+(decide (b=v)).toNat`
- [Across.side_eq](lean/ShortestCycleCover/FiveCycle.lean#L10) — `S a=S b`
- [list_degree](lean/ShortestCycleCover/FiveCycle.lean#L14) — `G.degree (edgeListMask es) v=nsum es (G.incidences v)`
- [five_cycle](lean/ShortestCycleCover/FiveCycle.lean#L23) — `G.Pentagon (edgeListMask [u,v,w,x,y])`

</details>

<details>
<summary>FlowLift · 19 theorems</summary>

- [boundary_xor](lean/ShortestCycleCover/FlowLift.lean#L8) — `G.boundary (fun e => F e ^^ J e) v = (G.boundary F v ^^ G.boundary J v)`
- [boundary_single](lean/ShortestCycleCover/FlowLift.lean#L14) — `G.boundary (fun i => decide (e=i)) v = G.endParity v e`
- [boundary_cut](lean/ShortestCycleCover/FlowLift.lean#L24) — `nsum G.vertices (fun v => (S v).toNat*(G.boundary f v).toNat)%2 = G.crossing f S%2`
- [joined_refl](lean/ShortestCycleCover/FlowLift.lean#L45) — `G.Joined F a a`
- [joined_trans](lean/ShortestCycleCover/FlowLift.lean#L48) — `G.Joined F a c`
- [joined_symm](lean/ShortestCycleCover/FlowLift.lean#L58) — `G.Joined F b a`
- [joined_edge](lean/ShortestCycleCover/FlowLift.lean#L63) — `G.Joined F (G.tail e) (G.head e)`
- [closed_component](lean/ShortestCycleCover/FlowLift.lean#L67) — `∃ S : G.Vertex → Bool, (∀ w, S w=true ↔ G.Joined F v w) ∧ ∀ e, F e=true → G.cut S e=false`
- [count_strict](lean/ShortestCycleCover/FlowLift.lean#L78) — `nsum xs f < nsum xs g`
- [binary_lift](lean/ShortestCycleCover/FlowLift.lean#L92) — `∃ g : G.Mask, G.Even g ∧ ∀ e, F e=false → g e=f e`
- [representative_closed](lean/ShortestCycleCover/FlowLift.lean#L157) — `(G.fiberSetoid F).r (G.representative F v) v`
- [representative_edge](lean/ShortestCycleCover/FlowLift.lean#L161) — `G.representative F (G.tail e) = G.representative F (G.head e)`
- [even_balanced](lean/ShortestCycleCover/FlowLift.lean#L178) — `G.crossing f S%2=0`
- [balanced_even](lean/ShortestCycleCover/FlowLift.lean#L186) — `G.Even f`
- [project_even](lean/ShortestCycleCover/FlowLift.lean#L195) — `(G.collapse F).Even f`
- [collapse_odd_five](lean/ShortestCycleCover/FlowLift.lean#L198) — `(G.collapse F).OddFive`
- [lift_even](lean/ShortestCycleCover/FlowLift.lean#L203) — `∃ g : G.Mask, G.Even g ∧ ∀ e, F e=false → g e=f e`
- [lift_flow](lean/ShortestCycleCover/FlowLift.lean#L215) — `∃ t : G.Flow, ∀ e, F e=false → t.fst e=q.fst e ∧ t.snd e=q.snd e`
- [exterior_flow](lean/ShortestCycleCover/FlowLift.lean#L221) — `∃ q : G.Flow, ∀ e, F e=false → q.support e=true`

</details>

<details>
<summary>Forest · 4 theorems</summary>

- [merge_lift](lean/ShortestCycleCover/Forest.lean#L14) — `∃ g : G.Mask, G.Even g ∧ ∀ i, i≠e → g i=f i`
- [forest_nonloop](lean/ShortestCycleCover/Forest.lean#L27) — `G.tail e ≠ G.head e`
- [erase_count](lean/ShortestCycleCover/Forest.lean#L39) — `((List.finRange n).filter f).length = ((List.finRange n).filter (eraseBit f a)).length+1`
- [forest_size](lean/ShortestCycleCover/Forest.lean#L49) — `G.size F < (G.vertices.filter active).length`

</details>

<details>
<summary>ForestReserves · 5 theorems</summary>

- [forest_partition](lean/ShortestCycleCover/ForestReserves.lean#L8) — `G.size F+k ≤ (G.vertices.filter active).length`
- [six_changed](lean/ShortestCycleCover/ForestReserves.lean#L42) — `r=0 ∨ g=0`
- [six_unchanged](lean/ShortestCycleCover/ForestReserves.lean#L45) — `short ≤ 2`
- [palette_reserve](lean/ShortestCycleCover/ForestReserves.lean#L50) — `nsum (List.finRange 6) (fun i => 2*(decide (shuffle i (x,y)=redColor)).toNat+(decide (shuffle i (x,y)=greenColor)).toNat)=6`
- [connected_from_reserve](lean/ShortestCycleCover/ForestReserves.lean#L61) — `(C.length:Rat) ≤ max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3)`

</details>

<details>
<summary>ForestSlots · 2 theorems</summary>

- [forest_covered](lean/ShortestCycleCover/ForestSlots.lean#L7) — `Q.size R≤(Q.vertices.filter V).length`
- [forest_slots](lean/ShortestCycleCover/ForestSlots.lean#L21) — `Q.size R+slots.length≤(Q.vertices.filter V).length`

</details>

<details>
<summary>GeneralEars · 5 theorems</summary>

- [surviving_even](lean/ShortestCycleCover/GeneralEars.lean#L6) — `(G.collapse R).Even (surviving F R)`
- [complete_ears](lean/ShortestCycleCover/GeneralEars.lean#L17) — `∃ es : List G.Mask, EarSchedule G es ∧ earUnion es=F ∧ (G.representatives F).length+G.earCost es ≤ G.n`
- [ear_decomposition](lean/ShortestCycleCover/GeneralEars.lean#L64) — `∃ ears : List G.Mask, EarSchedule G ears ∧ earUnion ears=F ∧ (G.representatives F).length+G.earCost ears ≤ G.n`
- [single_factor_ear_row](lean/ShortestCycleCover/GeneralEars.lean#L82) — `6*C.length+5*G.size F+3 ≤ 11*G.m+3*G.n`
- [minimum_degree_ear_bound](lean/ShortestCycleCover/GeneralEars.lean#L107) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ 29*(G.m:Rat)/18-(2*(G.m:Rat)-3*(G.n:Rat))/6-1/2`

</details>

<details>
<summary>GeneralFactors · 6 theorems</summary>

- [Distribution.congr](lean/ShortestCycleCover/GeneralFactors.lean#L5) — `D.mean f=D.mean g`
- [loops_cut](lean/ShortestCycleCover/GeneralFactors.lean#L16) — `(G.addLoops vs).crossing f S=G.crossing (fun e => f (e.castAdd vs.length)) S`
- [loops_size](lean/ShortestCycleCover/GeneralFactors.lean#L24) — `(G.addLoops vs).size ((G.addLoops vs).cut S)=G.size (G.cut S)`
- [loops_degree](lean/ShortestCycleCover/GeneralFactors.lean#L28) — `(G.addLoops vs).degree f v=G.degree (fun e => f (e.castAdd vs.length)) v+ 2*nsum (List.finRange vs.length) (fun i => if f (i.natAdd G.m) then (decide (vs[i]=v)).toNat else 0)`
- [degree_two_omission](lean/ShortestCycleCover/GeneralFactors.lean#L38) — `decide (G.degree F v=0)= !F e`
- [factors_with_omissions](lean/ShortestCycleCover/GeneralFactors.lean#L53) — `let n₂ := (G.vertices.filter (fun v => decide (G.wholeDegree v=2))).length ∃ (H : Graph) (D : Distribution H.Mask) (factor : H.Mask → G.Mask), (∀ M ∈ D.outcomes, G.Even (factor M) ∧ G.OddFiveAfter (factor M) ∧ ∀ v, 3 ≤ G.wholeDegree v → 2 ≤ G.degree (factor M) v) ∧ (∀ e, D.mean (fun M => indicator (factor M e))=2/3) ∧ D.mean (fun M => (G.size (factor M):Rat))=2*(G.m:Rat)/3 ∧ D.mean (fun M => ((G.vertices.filter (fun v => decide (G.degree (factor M) v=0))).length:Rat))=(n₂:Rat)/3`

</details>

<details>
<summary>GeneralLog · 4 theorems</summary>

- [Distribution.at_least_mean](lean/ShortestCycleCover/GeneralLog.lean#L7) — `∃ x ∈ D.outcomes, D.mean f ≤ f x`
- [degree_counts](lean/ShortestCycleCover/GeneralLog.lean#L30) — `G.lowCount+G.highCount=G.n ∧ G.lowCount ≤ G.m ∧ 3*G.n ≤ 2*G.m+G.lowCount`
- [decompose_factor](lean/ShortestCycleCover/GeneralLog.lean#L56) — `∃ cs : List (ThreadCircuit G), DisjointCircuits G cs ∧ earUnion (cs.map ThreadCircuit.mask)=F ∧ ∀ c ∈ cs, c.geometry.j ≤ G.highCount`
- [log_from_threads](lean/ShortestCycleCover/GeneralLog.lean#L88) — `∃ C : G.Cover, IsShortest C ∧ let k := 5*G.m-3*C.length 2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18)`

</details>

<details>
<summary>GeneralProjection · 5 theorems</summary>

- [weighted_minimum_three](lean/ShortestCycleCover/GeneralProjection.lean#L10) — `∃ B : G.Cover, 135*multiplicityCost B extra≤212*G.m+59*G.degreeSurplus+300*extra.length`
- [used_surplus](lean/ShortestCycleCover/GeneralProjection.lean#L50) — `G.withoutIsolates.degreeSurplus=G.degreeSurplus`
- [Smoothing.statistics](lean/ShortestCycleCover/GeneralProjection.lean#L60) — `a.graph.lowCount+1=G.lowCount ∧ a.graph.degreeSurplus=G.degreeSurplus`
- [weighted_projection_row](lean/ShortestCycleCover/GeneralProjection.lean#L79) — `∃ C : G.Cover, 135*multiplicityCost C extra≤212*G.m+88*G.lowCount+59*G.degreeSurplus+300*extra.length`
- [second_projection_row](lean/ShortestCycleCover/GeneralProjection.lean#L103) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(212*(G.m:Rat)+88*(G.lowCount:Rat)+59*(G.degreeSurplus:Rat))/135`

</details>

<details>
<summary>GeneralRows · 3 theorems</summary>

- [used_low_count](lean/ShortestCycleCover/GeneralRows.lean#L5) — `G.withoutIsolates.lowCount=G.lowCount`
- [degree_surplus_balance](lean/ShortestCycleCover/GeneralRows.lean#L18) — `G.degreeSurplus+3*G.n=2*G.m+G.lowCount`
- [first_ear_row](lean/ShortestCycleCover/GeneralRows.lean#L27) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(29*(G.m:Rat)+(G.lowCount:Rat))/18-(G.degreeSurplus:Rat)/6-1/2`

</details>

<details>
<summary>GoodFlow · 1 theorem</summary>

- [published_projection](lean/ShortestCycleCover/GoodFlow.lean#L62) — `∃ A B : (G.core D).Cover, 3*A.length+6*B.length+9*(G.size D)+3*G.size (fun e => D e && !F e) ≤ 14*G.m+6*ps.length`

</details>

<details>
<summary>Graph · 4 theorems</summary>

- [parity_xor](lean/ShortestCycleCover/Graph.lean#L30) — `parity xs (fun x => f x ^^ g x) = (parity xs f ^^ parity xs g)`
- [even_xor](lean/ShortestCycleCover/Graph.lean#L51) — `G.Even (fun e => f e ^^ g e)`
- [coverA_multiplicity](lean/ShortestCycleCover/Graph.lean#L95) — `(coverA F evenF q ext).multiplicity e = (if F e then (if q.support e then 1 else 3) else 2)`
- [coverB_multiplicity](lean/ShortestCycleCover/Graph.lean#L115) — `(coverB F U W ef eu ew ext).multiplicity e = (if F e then 1 + (W e).toNat else 2 * (U e).toNat + (W e).toNat)`

</details>

<details>
<summary>GraphBounds · 4 theorems</summary>

- [log_of_core_geometry](lean/ShortestCycleCover/GraphBounds.lean#L25) — `∃ C : G.Cover, IsShortest C ∧ 3*C.length ≤ 5*G.m ∧ 2*G.m ≤ (5*G.m-3*C.length)*2^(4*(5*G.m-3*C.length)-6)`
- [OptimalComponent.union_bound](lean/ShortestCycleCover/GraphBounds.lean#L74) — `let a := unions xs IsShortest a.C ∧ 2*a.G.m ≤ (5*a.G.m-3*a.C.length)*2^(4*(5*a.G.m-3*a.C.length)-6) ∧ a.G.m^3 < 2^(13*(5*a.G.m-3*a.C.length)-18)`
- [circuit_component](lean/ShortestCycleCover/GraphBounds.lean#L81) — `∃ a : OptimalComponent, a.G=G`
- [general_component](lean/ShortestCycleCover/GraphBounds.lean#L88) — `∃ a : OptimalComponent, a.G=G`

</details>

<details>
<summary>IncidenceSums · 5 theorems</summary>

- [single_index](lean/ShortestCycleCover/IncidenceSums.lean#L18) — `nsum (List.finRange n) (fun q => (decide (p=q)).toNat)=1`
- [endpoint_spokes](lean/ShortestCycleCover/IncidenceSums.lean#L22) — `nsum (List.finRange n) (fun p => (belongs p x ^^ belongs p y).toNat)=2*(joins x y).toNat+(crosses x y).toNat`
- [RingFamily.vertex_membership](lean/ShortestCycleCover/IncidenceSums.lean#L37) — `G.verticesOf (f.mask p) v=belongs p (f.owner v)`
- [RingFamily.port_sum](lean/ShortestCycleCover/IncidenceSums.lean#L55) — `nsum (List.finRange 5) (fun i => w ((f.ports p).port i))= nsum G.edges (fun e => if G.cut (G.verticesOf (f.mask p)) e then w e else 0)`
- [RingFamily.all_ports_sum](lean/ShortestCycleCover/IncidenceSums.lean#L64) — `nsum (List.finRange f.n) (fun p => nsum (List.finRange 5) (fun i => w ((f.ports p).port i)))= nsum G.edges (fun e => (2*(f.link e).toNat+(f.cross e).toNat)*w e)`

</details>

<details>
<summary>IsolatedPentagons · 13 theorems</summary>

- [degree_hits_end](lean/ShortestCycleCover/IsolatedPentagons.lean#L6) — `0<G.degree P (G.tail e) ∧ 0<G.degree P (G.head e)`
- [internal_edges](lean/ShortestCycleCover/IsolatedPentagons.lean#L15) — `G.verticesOf P (G.tail e)=true ∧ G.verticesOf P (G.head e)=true`
- [circuit_order](lean/ShortestCycleCover/IsolatedPentagons.lean#L19) — `(G.vertices.filter (G.verticesOf P)).length=G.size P`
- [span_degree](lean/ShortestCycleCover/IsolatedPentagons.lean#L32) — `G.degree (fun _ => true) v = G.degree P v + G.degree M v + G.degree (fun e => !(P e || M e)) v`
- [isolated_vertices](lean/ShortestCycleCover/IsolatedPentagons.lean#L41) — `G.verticesOf P v=true → G.verticesOf Q v=false`
- [pentagon_packing](lean/ShortestCycleCover/IsolatedPentagons.lean#L49) — `5*ps.length ≤ G.n`
- [selected_cut](lean/ShortestCycleCover/IsolatedPentagons.lean#L75) — `M e=true`
- [uniform_selection](lean/ShortestCycleCover/IsolatedPentagons.lean#L97) — `D.mean (fun M => indicator (selects P M)) ≤ 1/6`
- [allMasks_complete](lean/ShortestCycleCover/IsolatedPentagons.lean#L149) — `f ∈ allMasks n`
- [distinct_list](lean/ShortestCycleCover/IsolatedPentagons.lean#L161) — `∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs`
- [isolated_family](lean/ShortestCycleCover/IsolatedPentagons.lean#L170) — `∃ ps : List G.Mask, ps.Nodup ∧ ∀ P, P ∈ ps ↔ G.IsolatedPentagon P`
- [unrestricted_cubic](lean/ShortestCycleCover/IsolatedPentagons.lean#L178) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (212/135)*(G.m:Rat)`
- [sparse_pentagon_cubic](lean/ShortestCycleCover/IsolatedPentagons.lean#L192) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat)`

</details>

<details>
<summary>IsolatedRing · 4 theorems</summary>

- [Across.cut_eq](lean/ShortestCycleCover/IsolatedRing.lean#L7) — `G.cut S e=(S a ^^ S b)`
- [RimPorts.unique_port](lean/ShortestCycleCover/IsolatedRing.lean#L11) — `i=j`
- [RimPorts.unique_far](lean/ShortestCycleCover/IsolatedRing.lean#L18) — `i=j`
- [RimPorts.five_spokes](lean/ShortestCycleCover/IsolatedRing.lean#L49) — `∃ geom : FiveSpokes G C, geom.port=s.port ∧ geom.side=G.verticesOf C`

</details>

<details>
<summary>Isolates · 8 theorems</summary>

- [mem_used](lean/ShortestCycleCover/Isolates.lean#L7) — `v ∈ G.usedVertices ↔ 0<G.wholeDegree v`
- [used_get](lean/ShortestCycleCover/Isolates.lean#L13) — `G.usedVertices.get (G.usedIndex v h)=v`
- [used_index_eq](lean/ShortestCycleCover/Isolates.lean#L16) — `G.usedIndex v h=i ↔ v=(G.usedVertices.get i)`
- [used_degree](lean/ShortestCycleCover/Isolates.lean#L31) — `G.withoutIsolates.degree f i=G.degree f (G.usedVertices.get i)`
- [used_even](lean/ShortestCycleCover/Isolates.lean#L38) — `G.withoutIsolates.Even f ↔ G.Even f`
- [used_bridgeless](lean/ShortestCycleCover/Isolates.lean#L48) — `G.withoutIsolates.Bridgeless`
- [used_minimum_two](lean/ShortestCycleCover/Isolates.lean#L57) — `2≤G.withoutIsolates.wholeDegree v`
- [restore_shortest](lean/ShortestCycleCover/Isolates.lean#L82) — `IsShortest (G.restoreIsolates C)`

</details>

<details>
<summary>LocalLog · 4 theorems</summary>

- [three_representatives](lean/ShortestCycleCover/LocalLog.lean#L5) — `∃ a b c, ∀ x ∈ ls, x=a ∨ x=b ∨ x=c`
- [terminal_class_bound](lean/ShortestCycleCover/LocalLog.lean#L14) — `G.size C ≤ 4*G.size (G.threadPrefix C ls)+(G.size C-4*zeros C t)`
- [prefix_iteration](lean/ShortestCycleCover/LocalLog.lean#L42) — `let Δ := G.size C-4*zeros C t G.size C+3*Δ ≤ 4*(2^(ls.length-3))*(G.size (G.threadPrefix C ls)+Δ)`
- [all_circuit_gain](lean/ShortestCycleCover/LocalLog.lean#L80) — `∃ t : G.Flow, sameOutside C q t ∧ 4*zeros C t*LogSaving.K G.highCount+G.size C ≤ G.size C*LogSaving.K G.highCount`

</details>

<details>
<summary>LogAsymptotic · 1 theorem</summary>

- [asymptotic_twelve](lean/ShortestCycleCover/LogAsymptotic.lean#L7) — `m.log2+6 ≤ 4*k+(m.log2+1).log2`

</details>

<details>
<summary>LogSaving · 18 theorems</summary>

- [K_pos](lean/ShortestCycleCover/LogSaving.lean#L7) — `1 ≤ K j`
- [K_le_pow](lean/ShortestCycleCover/LogSaving.lean#L8) — `K j ≤ 2^(j-1)`
- [K_mono](lean/ShortestCycleCover/LogSaving.lean#L12) — `K i ≤ K j`
- [class_interval](lean/ShortestCycleCover/LogSaving.lean#L17) — `a + 3*z ≤ a+b+c+d ∧ b + 3*z ≤ a+b+c+d ∧ c + 3*z ≤ a+b+c+d ∧ d + 3*z ≤ a+b+c+d`
- [two_lifts](lean/ShortestCycleCover/LogSaving.lean#L23) — `q ≤ S+Δ`
- [recurrence](lean/ShortestCycleCover/LogSaving.lean#L27) — `S+q ≤ 2*S+Δ`
- [iterate](lean/ShortestCycleCover/LogSaving.lean#L29) — `S r ≤ (2^r-1)*Δ`
- [choose_stop](lean/ShortestCycleCover/LogSaving.lean#L43) — `∃ r, r ≤ limit ∧ ℓ ≤ 4*S r+Δ ∧ ∀ i, i<r → S (i+1) ≤ 2*S i+Δ`
- [three_labels](lean/ShortestCycleCover/LogSaving.lean#L61) — `∃ a : Fin 4, a ∉ xs`
- [K_formula](lean/ShortestCycleCover/LogSaving.lean#L71) — `K j = 4*(2^(j-3)-1)+1`
- [local_gain](lean/ShortestCycleCover/LogSaving.lean#L76) — `ℓ ≤ K j * Δ`
- [core_implicit](lean/ShortestCycleCover/LogSaving.lean#L92) — `2*m ≤ k*2^(4*k-6)`
- [pure_circuit](lean/ShortestCycleCover/LogSaving.lean#L103) — `2*m ≤ (2*m)*2^(4*(2*m)-6)`
- [component_sum](lean/ShortestCycleCover/LogSaving.lean#L107) — `2*(xs.map m).sum ≤ (xs.map k).sum*2^(4*(xs.map k).sum-6)`
- [strict_power](lean/ShortestCycleCover/LogSaving.lean#L127) — `m^3 < 2^(13*k-18)`
- [factor_gain](lean/ShortestCycleCover/LogSaving.lean#L158) — `4*(cs.map ThreadCounts.zeros).sum*K v + (cs.map ThreadCounts.length).sum ≤ (cs.map ThreadCounts.length).sum*K v`
- [cover_gain](lean/ShortestCycleCover/LogSaving.lean#L174) — `m ≤ k*K`
- [exponent_comparison](lean/ShortestCycleCover/LogSaving.lean#L182) — `2^(13*k-18) < 2^(42*k)`

</details>

<details>
<summary>MarkedMatching · 6 theorems</summary>

- [DummyOwnership.marked_size](lean/ShortestCycleCover/MarkedMatching.lean#L8) — `H.size (o.marked ns)=nsum ns (fun P => H.size (o.leaves P))`
- [FactorQuotient.part_vertices](lean/ShortestCycleCover/MarkedMatching.lean#L18) — `H.verticesOf (z.part i) v=decide (z.atVertex v=i)`
- [FactorQuotient.matching_degree](lean/ShortestCycleCover/MarkedMatching.lean#L22) — `z.graph.degree M i=(H.vertices.filter (fun v => decide (z.atVertex v=i))).length`
- [degree_submask](lean/ShortestCycleCover/MarkedMatching.lean#L35) — `H.degree a v≤H.degree b v`
- [selected_node_iff](lean/ShortestCycleCover/MarkedMatching.lean#L43) — `selectedNode z ns i=true ↔ z.part i ∈ ns`
- [DummyOwnership.marked_geometry](lean/ShortestCycleCover/MarkedMatching.lean#L46) — `let T := o.marked ns let sel := selectedNode z ns Submask T D ∧ (∀ e,T e=true → z.graph.tail e≠z.graph.head e) ∧ (∀ e,T e=true → sel (z.graph.tail e)=true ∨ sel (z.graph.head e)=true) ∧ (∀ v,sel v=true → z.graph.degree T v≤5)`

</details>

<details>
<summary>MarkedRank · 6 theorems</summary>

- [representative_idem](lean/ShortestCycleCover/MarkedRank.lean#L5) — `G.representative T (G.representative T v)=G.representative T v`
- [rankRoot_class](lean/ShortestCycleCover/MarkedRank.lean#L17) — `G.representative T (G.rankRoot T sel v)=G.representative T v`
- [rankRoot_same](lean/ShortestCycleCover/MarkedRank.lean#L24) — `G.rankRoot T sel u=G.rankRoot T sel v`
- [rankRoot_prefers](lean/ShortestCycleCover/MarkedRank.lean#L28) — `sel (G.rankRoot T sel u)=false`
- [rank_difference](lean/ShortestCycleCover/MarkedRank.lean#L37) — `G.rankByRoots root+(G.vertices.filter (fun v => decide (root v=v))).length=G.n`
- [marked_rank](lean/ShortestCycleCover/MarkedRank.lean#L45) — `G.size T ≤ 5*G.rankByRoots (G.rankRoot T selected)`

</details>

<details>
<summary>Matching · 20 theorems</summary>

- [nsum_nil](lean/ShortestCycleCover/Matching.lean#L6) — `nsum [] f=0`
- [nsum_cons](lean/ShortestCycleCover/Matching.lean#L7) — `nsum (x::xs) f = f x + nsum xs f`
- [nsum_add](lean/ShortestCycleCover/Matching.lean#L10) — `nsum xs (fun x => f x+g x) = nsum xs f+nsum xs g`
- [nsum_scale](lean/ShortestCycleCover/Matching.lean#L16) — `nsum xs (fun x => c*f x) = c*nsum xs f`
- [nsum_zero](lean/ShortestCycleCover/Matching.lean#L22) — `nsum xs f=0`
- [nsum_swap](lean/ShortestCycleCover/Matching.lean#L28) — `nsum xs (fun x => nsum ys (f x)) = nsum ys (fun y => nsum xs (fun x => f x y))`
- [nsum_congr](lean/ShortestCycleCover/Matching.lean#L34) — `nsum xs f = nsum xs g`
- [nsum_member](lean/ShortestCycleCover/Matching.lean#L37) — `f x ≤ nsum xs f`
- [nsum_pick](lean/ShortestCycleCover/Matching.lean#L45) — `nsum xs (fun a => if x=a then f a else 0) = if x ∈ xs then f x else 0`
- [nsum_bool](lean/ShortestCycleCover/Matching.lean#L56) — `nsum xs (fun x => (f x).toNat) = (xs.filter f).length`
- [rat_nsum](lean/ShortestCycleCover/Matching.lean#L62) — `(nsum xs f : Rat)=total xs (fun x => (f x : Rat))`
- [endpoint_count](lean/ShortestCycleCover/Matching.lean#L74) — `nsum G.vertices (fun v => (S v).toNat * (if F e then (decide (G.tail e=v)).toNat + (decide (G.head e=v)).toNat else 0)) = 2*(F e && S (G.tail e) && S (G.head e)).toNat + (F e && G.cut S e).toNat`
- [handshake](lean/ShortestCycleCover/Matching.lean#L88) — `nsum G.vertices (fun v => (S v).toNat * G.degree F v) = 2*G.internal F S + G.crossing F S`
- [regular_cut](lean/ShortestCycleCover/Matching.lean#L97) — `b*(G.vertices.filter S).length=2*G.internal F S+G.crossing F S`
- [cubic_cut](lean/ShortestCycleCover/Matching.lean#L104) — `3*(G.vertices.filter S).length=2*G.internal (fun _ => true) S + G.size (G.cut S)`
- [cubic_order](lean/ShortestCycleCover/Matching.lean#L108) — `3*G.n=2*G.m`
- [cubic_loopless](lean/ShortestCycleCover/Matching.lean#L116) — `G.head e ≠ G.tail e`
- [rat_size](lean/ShortestCycleCover/Matching.lean#L135) — `(G.size F : Rat) = total G.edges (fun e => indicator (F e))`
- [uniform_fractional](lean/ShortestCycleCover/Matching.lean#L140) — `G.fractional (fun _ => 1/3)`
- [uniform_matchings](lean/ShortestCycleCover/Matching.lean#L163) — `∃ d : Distribution G.Mask, (∀ M ∈ d.outcomes, G.Matching M ∧ 0<d.weight M) ∧ ∀ e, d.mean (fun M => indicator (M e))=1/3`

</details>

<details>
<summary>MatchingProjection · 1 theorem</summary>

- [matching_projection](lean/ShortestCycleCover/MatchingProjection.lean#L10) — `let ns := ps.filter (fun P => selects P M) let marked := ns.filter (fun P => decide (0<H.size (o.internal P))) 45*L+45*H.size D+15*H.size (fun e => D e && M e)+30*marked.length+6*nsum ns (fun P => H.size (o.leaves P))+15*nsum extra (fun i => (M ((H.realEdges D).get i)).toNat)≤ 70*H.m+30*ns.length+105*extra.length`

</details>

<details>
<summary>MergedCover · 1 theorem</summary>

- [merged_cover](lean/ShortestCycleCover/MergedCover.lean#L9) — `∃ B : (G.core D).Cover, B.length ≤ (G.core D).m + 2*G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q redColor) + G.size (colorEdges (G:=(G.collapse (earUnion ears)).collapse T) q greenColor) + (ears.map (fun C => G.size C/2)).sum`

</details>

<details>
<summary>MinDegThree · 15 theorems</summary>

- [assigned_count](lean/ShortestCycleCover/MinDegThree.lean#L10) — `ports.count .internal + ports.count .spoke ≤ ports.length`
- [pentagon_capacity](lean/ShortestCycleCover/MinDegThree.lean#L16) — `let ports := (List.finRange 5).map parent ports.count .internal + ports.count .spoke ≤ 5`
- [RootedTree.ownership](lean/ShortestCycleCover/MinDegThree.lean#L39) — `(t.root :: t.assigned) = t.vertices`
- [RootedTree.distinct_children](lean/ShortestCycleCover/MinDegThree.lean#L47) — `t.assigned.Nodup`
- [group_rank](lean/ShortestCycleCover/MinDegThree.lean#L62) — `g.marked ≤ 5*(g.k-1)`
- [group_saving](lean/ShortestCycleCover/MinDegThree.lean#L68) — `g.lost + (g.k-1) ≤ 3*(g.k-1)`
- [rank_and_saving](lean/ShortestCycleCover/MinDegThree.lean#L71) — `(gs.map MergedGroup.marked).sum ≤ 5*(gs.map (fun g => g.k-1)).sum ∧ (gs.map MergedGroup.lost).sum + (gs.map (fun g => g.k-1)).sum ≤ 3*(gs.map (fun g => g.k-1)).sum`
- [endpoint_saving](lean/ShortestCycleCover/MinDegThree.lean#L83) — `((i:Rat)+x)/45 ≤ (2/3)*(1/6-π+π*(hasInternal i + (x:Rat)/5))`
- [dummy_saving](lean/ShortestCycleCover/MinDegThree.lean#L109) — `s/45 ≤ u/45 + total ps Pentagon.saving`
- [projection](lean/ShortestCycleCover/MinDegThree.lean#L121) — `L ≤ (212*m+88*n₂+59*s)/135`
- [combined](lean/ShortestCycleCover/MinDegThree.lean#L127) — `L ≤ (2347*m+323*n₂)/1467-59/163`
- [weights](lean/ShortestCycleCover/MinDegThree.lean#L131) — `(118/163)*((29*m+n₂)/18-s/6-1/2) + (45/163)*((212*m+88*n₂+59*s)/135) = (2347*m+323*n₂)/1467-59/163`
- [components](lean/ShortestCycleCover/MinDegThree.lean#L136) — `total xs len ≤ (2347/1467)*total xs edges - (59/163)*(xs.length:Rat)`
- [below_eight_fifths](lean/ShortestCycleCover/MinDegThree.lean#L148) — `(8/5 : Rat)-2347/1467 = 1/7335 ∧ (2347/1467 : Rat) < 8/5`
- [projection_from_covers](lean/ShortestCycleCover/MinDegThree.lean#L153) — `L ≤ (212*m+88*n₂+59*s)/135`

</details>

<details>
<summary>MinimumDegreeBound · 4 theorems</summary>

- [weighted_selected](lean/ShortestCycleCover/MinimumDegreeBound.lean#L6) — `(nsum (ps.filter pick) x:Rat)=total ps (fun P => (x P:Rat)*indicator (pick P))`
- [selected_internal](lean/ShortestCycleCover/MinimumDegreeBound.lean#L10) — `(((ps.filter pick).filter (fun P => decide (0<i P))).length:Rat)= total ps (fun P => MinDeg.hasInternal (i P)*indicator (pick P))`
- [projection_average](lean/ShortestCycleCover/MinimumDegreeBound.lean#L17) — `(L:Rat)≤(212*(H.m:Rat)-153*(H.size dummy:Rat)+300*(extra.length:Rat))/135`
- [minimum_degree_bound](lean/ShortestCycleCover/MinimumDegreeBound.lean#L70) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (212*(G.m:Rat)+59*(2*(G.m:Rat)-3*(G.n:Rat)))/135 ∧ (C.length:Rat) ≤ (2347/1467)*(G.m:Rat)-59/163`

</details>

<details>
<summary>OmittedVertices · 5 theorems</summary>

- [untouched_rep](lean/ShortestCycleCover/OmittedVertices.lean#L5) — `G.representative F w=v ↔ w=v`
- [untouched_degree](lean/ShortestCycleCover/OmittedVertices.lean#L17) — `(G.collapse F).wholeDegree v=G.wholeDegree v`
- [two_edge_thread](lean/ShortestCycleCover/OmittedVertices.lean#L23) — `∃ a : Q.Edge, ∀ e, Q.endParity v e=true → Q.AlongThread e a`
- [ear_bound_with_omissions](lean/ShortestCycleCover/OmittedVertices.lean#L94) — `6*C.length+5*G.size F+2*(G.vertices.filter (G.omittedMask F)).length+3 ≤ 11*G.m+3*G.n`
- [general_ear_row](lean/ShortestCycleCover/OmittedVertices.lean#L132) — `let n₂ : Rat := (G.vertices.filter (fun v => decide (G.wholeDegree v=2))).length let s := 2*(G.m:Rat)-3*(G.n:Rat)+n₂ ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (29*(G.m:Rat)+n₂)/18-s/6-1/2`

</details>

<details>
<summary>OriginalDiscounts · 8 theorems</summary>

- [shuffle_injective](lean/ShortestCycleCover/OriginalDiscounts.lean#L8) — `a=b`
- [shuffle_nonzero](lean/ShortestCycleCover/OriginalDiscounts.lean#L12) — `shuffle j a≠(false,false)`
- [shuffle_preimage](lean/ShortestCycleCover/OriginalDiscounts.lean#L16) — `∃ b : Color, b≠(false,false) ∧ shuffle j b=a`
- [paint_label](lean/ShortestCycleCover/OriginalDiscounts.lean#L36) — `label (paintInterior z q j) e=if F e then blueColor else shuffle j (label q e)`
- [paint_full](lean/ShortestCycleCover/OriginalDiscounts.lean#L42) — `(paintInterior z q j).support e=true`
- [small](lean/ShortestCycleCover/OriginalDiscounts.lean#L75) — `g.value≤2`
- [populated](lean/ShortestCycleCover/OriginalDiscounts.lean#L80) — `∃ v,v ∈ g.vertices`
- [mean_credit](lean/ShortestCycleCover/OriginalDiscounts.lean#L89) — `nsum (List.finRange 6) (fun j => g.credit j)=6*g.value`

</details>

<details>
<summary>OwnedPentagons · 7 theorems</summary>

- [dummy_ownership](lean/ShortestCycleCover/OwnedPentagons.lean#L13) — `Nonempty (DummyOwnership H D)`
- [DummyOwnership.count](lean/ShortestCycleCover/OwnedPentagons.lean#L25) — `H.size E≤(H.vertices.filter V).length`
- [DummyOwnership.split](lean/ShortestCycleCover/OwnedPentagons.lean#L37) — `H.size (o.internal P)+H.size (o.leaves P)=H.size (o.assigned P)`
- [DummyOwnership.five](lean/ShortestCycleCover/OwnedPentagons.lean#L42) — `H.size (o.internal P)+H.size (o.leaves P)≤5`
- [DummyOwnership.total](lean/ShortestCycleCover/OwnedPentagons.lean#L48) — `H.size D≤H.n-5*ps.length+nsum ps (fun P => H.size (o.internal P)+H.size (o.leaves P))`
- [selected_no_chord](lean/ShortestCycleCover/OwnedPentagons.lean#L71) — `P e=true`
- [DummyOwnership.rim_dummy](lean/ShortestCycleCover/OwnedPentagons.lean#L94) — `∃ e,P e=true ∧ D e=true`

</details>

<details>
<summary>Ownership · 2 theorems</summary>

- [forest_contract_edge](lean/ShortestCycleCover/Ownership.lean#L5) — `(G.merge (G.tail e) (G.head e)).Forest (eraseBit F e)`
- [forest_owners](lean/ShortestCycleCover/Ownership.lean#L24) — `∃ owner : G.Edge → G.Vertex, (∀ i, F i=true → owner i=G.tail i ∨ owner i=G.head i) ∧ ∀ i j, F i=true → F j=true → owner i=owner j → i=j`

</details>

<details>
<summary>Palette · 7 theorems</summary>

- [color_xor](lean/ShortestCycleCover/Palette.lean#L11) — `(a.1 ^^ (a.1 ^^ b.1),a.2 ^^ (a.2 ^^ b.2))=b`
- [recolor](lean/ShortestCycleCover/Palette.lean#L15) — `∃ t : G.Flow, ∀ e, label t e = if f e then b else label q e`
- [prune](lean/ShortestCycleCover/Palette.lean#L36) — `∃ t : G.Flow, PrunedFrom q t ∧ ∀ a, a≠blueColor → G.Forest (colorEdges t a)`
- [palette_label](lean/ShortestCycleCover/Palette.lean#L83) — `label (palette q i) e=shuffle i (label q e)`
- [palette_counts](lean/ShortestCycleCover/Palette.lean#L99) — `((List.finRange 6).filter (fun i => decide (label (palette q i) e=a))).length=2`
- [coverB_length](lean/ShortestCycleCover/Palette.lean#L107) — `∃ C : G.Cover, C.length=G.m + 2*G.size (fun e => !F e && colorEdges q redColor e) + G.size (fun e => !F e && colorEdges q greenColor e) + usedOn F W`
- [EarSchedule.second_cover](lean/ShortestCycleCover/Palette.lean#L127) — `∃ C : G.Cover, C.length ≤ G.m+2*G.size (fun e => !(earUnion ears e) && colorEdges q redColor e)+ G.size (fun e => !(earUnion ears e) && colorEdges q greenColor e)+(ears.map (fun C => G.size C/2)).sum`

</details>

<details>
<summary>PentagonCoordinates · 3 theorems</summary>

- [separate_members](lean/ShortestCycleCover/PentagonCoordinates.lean#L42) — `p=q`
- [PentagonCoordinates.choose_chart](lean/ShortestCycleCover/PentagonCoordinates.lean#L55) — `∃ (x : PortChart G P) (z : PortIncidences G P x), z.indices.length ≤ 2*z.links.length+4*z.outside.length+11*(z.indices.filter x.center).length`
- [cyclic_four_from_coordinates](lean/ShortestCycleCover/PentagonCoordinates.lean#L137) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat)`

</details>

<details>
<summary>PentagonIncidence · 4 theorems</summary>

- [disjoint_any](lean/ShortestCycleCover/PentagonIncidence.lean#L6) — `(xs.any f).toNat=nsum xs (fun x => (f x).toNat)`
- [pentagon_region_size](lean/ShortestCycleCover/PentagonIncidence.lean#L25) — `(G.vertices.filter (G.pentagonRegion ps)).length=5*ps.length`
- [pentagon_rims_inside](lean/ShortestCycleCover/PentagonIncidence.lean#L36) — `5*ps.length ≤ G.internal (fun _ => true) (G.pentagonRegion ps)`
- [pentagon_double_count](lean/ShortestCycleCover/PentagonIncidence.lean#L60) — `let A := G.pentagonRegion ps let a := G.internal (fun _ => true) A-5*ps.length let b := G.internal (fun _ => true) (fun v => !A v) 20*ps.length+2*b=3*G.n+2*a`

</details>

<details>
<summary>PentagonRing · 7 theorems</summary>

- [nodup_of_cover](lean/ShortestCycleCover/PentagonRing.lean#L6) — `xs.Nodup`
- [list_of_five](lean/ShortestCycleCover/PentagonRing.lean#L23) — `∃ a b c d e, ls=[a,b,c,d,e]`
- [EdgeWalk.uncons](lean/ShortestCycleCover/PentagonRing.lean#L28) — `∃ w, G.Across e a w ∧ G.EdgeWalk w b es`
- [EdgeWalk.nil_end](lean/ShortestCycleCover/PentagonRing.lean#L32) — `a=b`
- [five_values_list](lean/ShortestCycleCover/PentagonRing.lean#L37) — `(List.finRange 5).map (fiveValues a b c d e)=[a,b,c,d,e]`
- [five_values_unique](lean/ShortestCycleCover/PentagonRing.lean#L39) — `i=j`
- [pentagon_ring](lean/ShortestCycleCover/PentagonRing.lean#L54) — `Nonempty (PentagonRing G C)`

</details>

<details>
<summary>PhysicalCounts · 11 theorems</summary>

- [nsum_map_values](lean/ShortestCycleCover/PhysicalCounts.lean#L6) — `nsum (xs.map f) g=nsum xs (fun a => g (f a))`
- [nsum_flat_values](lean/ShortestCycleCover/PhysicalCounts.lean#L9) — `nsum (xs.flatMap f) g=nsum xs (fun a => nsum (f a) g)`
- [nsum_append_values](lean/ShortestCycleCover/PhysicalCounts.lean#L15) — `nsum (xs++ys) g=nsum xs g+nsum ys g`
- [perm_of_sums](lean/ShortestCycleCover/PhysicalCounts.lean#L18) — `ls.Perm xs`
- [RingFamily.flags](lean/ShortestCycleCover/PhysicalCounts.lean#L22) — `((f.link e=false ∨ f.cross e=false) ∧ (f.outer e=false ∨ f.cross e=false))`
- [RingFamily.ports_perm](lean/ShortestCycleCover/PhysicalCounts.lean#L26) — `((List.finRange f.n).flatMap (fun p => (List.finRange 5).map (f.ports p).port)).Perm ((f.links base).map Prod.fst++(f.links base).map Prod.fst++G.edges.filter f.cross)`
- [RingFamily.external_star_sum](lean/ShortestCycleCover/PhysicalCounts.lean#L34) — `let vs := G.vertices.filter (fun v => !G.pentagonRegion ((List.finRange f.n).map f.mask) v) nsum vs (fun v => nsum (G.edges.filter (G.endParity v)) w)= nsum G.edges (fun e => ((f.cross e).toNat+2*(f.outer e).toNat)*w e)`
- [RingFamily.exterior_perm](lean/ShortestCycleCover/PhysicalCounts.lean#L58) — `((G.vertices.filter (fun v => !G.pentagonRegion ((List.finRange f.n).map f.mask) v)).flatMap (fun v => G.edges.filter (G.endParity v))).Perm (G.edges.filter f.cross++f.outsideEdges.map Prod.fst++f.outsideEdges.map Prod.fst)`
- [RingFamily.five_ends](lean/ShortestCycleCover/PhysicalCounts.lean#L67) — `(f.neighbors p).length+endpointUses ((f.links base).map Prod.snd) p=5`
- [count_once](lean/ShortestCycleCover/PhysicalCounts.lean#L96) — `(decide (a ∈ ls)).toNat=nsum ls (fun x => (decide (x=a)).toNat)`
- [RingFamily.capacity](lean/ShortestCycleCover/PhysicalCounts.lean#L104) — `(outerUsers (List.finRange f.n) f.neighbors v).length+endpointUses (f.outsideEdges.map Prod.snd) v≤3`

</details>

<details>
<summary>PhysicalPorts · 10 theorems</summary>

- [RingFamily.link_edges](lean/ShortestCycleCover/PhysicalPorts.lean#L18) — `(f.links base).map Prod.fst=G.edges.filter f.link`
- [RingFamily.out_edges](lean/ShortestCycleCover/PhysicalPorts.lean#L21) — `f.outsideEdges.map Prod.fst=G.edges.filter f.outer`
- [RingFamily.link_kind](lean/ShortestCycleCover/PhysicalPorts.lean#L24) — `f.link e=true ↔ f.shape e=.link`
- [RingFamily.out_kind](lean/ShortestCycleCover/PhysicalPorts.lean#L28) — `f.outer e=true ↔ f.shape e=.exterior`
- [RingFamily.spoke_ends](lean/ShortestCycleCover/PhysicalPorts.lean#L33) — `G.Across e ((f.ring p).node i) v ∧ f.owner v=none`
- [RingFamily.spoke_identifies](lean/ShortestCycleCover/PhysicalPorts.lean#L53) — `e=(f.ports p).port i ∧ (f.ports p).far i=v`
- [RingFamily.neighbor_of_shape](lean/ShortestCycleCover/PhysicalPorts.lean#L68) — `v ∈ f.neighbors p`
- [RingFamily.unique_neighbor_of_shape](lean/ShortestCycleCover/PhysicalPorts.lean#L73) — `e=g`
- [RingFamily.port_types](lean/ShortestCycleCover/PhysicalPorts.lean#L79) — `(∃ o, f.shape ((f.ports p).port i)=.spoke p i o) ∨ (f.shape ((f.ports p).port i)=.link ∧ ∃ uv ∈ (f.links base).map Prod.snd, p=uv.1 ∨ p=uv.2)`
- [RingFamily.vertex_types](lean/ShortestCycleCover/PhysicalPorts.lean#L98) — `(∃ p i, (G.edges.filter (G.endParity v)).Perm [(f.ports p).port i,(f.ring p).edge i,(f.ring p).edge (prev i)]) ∨ (∃ a b d, (G.edges.filter (G.endParity v)).Perm [a,b,d] ∧ (∀ e ∈ [a,b,d], f.shape e=.exterior ∨ ∃ p i, f.shape e=.spoke p i v) ∧ (∀ e ∈ [a,b,d], f.shape e=.exterior → ∃ uv ∈ f.outsideEdges.map Prod.snd, v=uv.1 ∨ v=uv.2))`

</details>

<details>
<summary>PortCover · 5 theorems</summary>

- [total_on_members](lean/ShortestCycleCover/PortCover.lean#L28) — `total xs f=k*(xs.length:Rat)`
- [PortIncidences.counts](lean/ShortestCycleCover/PortCover.lean#L32) — `20*z.indices.length+2*z.outside.length=3*G.n+2*z.links.length ∧ 5*z.indices.length+z.exteriorVertices.length=G.n ∧ 5*z.indices.length=2*z.links.length+z.crossing.length ∧ 3*z.exteriorVertices.length=z.crossing.length+2*z.outside.length`
- [PortIncidences.weighted_spokes](lean/ShortestCycleCover/PortCover.lean#L63) — `total z.indices z.spokeTotal=(5/3)*(z.indices.length:Rat)-(4/15)*(z.links.length:Rat)`
- [PortIncidences.center_saving](lean/ShortestCycleCover/PortCover.lean#L83) — `total z.indices (fun p => D.mean (fun M => indicator (selects (z.pent p) M))) ≤ (z.indices.length:Rat)/6-(z.links.length:Rat)/15-((z.indices.filter x.center).length:Rat)/30`
- [cyclic_four_from_ports](lean/ShortestCycleCover/PortCover.lean#L111) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat)`

</details>

<details>
<summary>PortWeights · 6 theorems</summary>

- [exterior_table](lean/ShortestCycleCover/PortWeights.lean#L18) — `let receives := decide (a=.high ∨ b=.high ∨ c=.high) a.value receives+b.value receives+c.value receives=15`
- [PortChart.port_units](lean/ShortestCycleCover/PortWeights.lean#L77) — `(x.role (x.port p i)).units = (if x.center p then centerSpoke i else noncenterSpoke (maskOf (x.drop p)) i)`
- [int_sum_perm](lean/ShortestCycleCover/PortWeights.lean#L85) — `(xs.map f).sum=(ys.map f).sum`
- [PortChart.vertex_units](lean/ShortestCycleCover/PortWeights.lean#L93) — `((G.edges.filter (G.endParity v)).map (fun e => (x.role e).units)).sum=15`
- [PortChart.vertex_sum](lean/ShortestCycleCover/PortWeights.lean#L125) — `total G.edges (fun e => weight (x.role e)*indicator (G.endParity v e))=1`
- [PortChart.matchings](lean/ShortestCycleCover/PortWeights.lean#L139) — `∃ D : Distribution G.Mask, (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧ ∀ e, D.mean (fun M => indicator (M e))=weight (x.role e)`

</details>

<details>
<summary>ProjectedA · 4 theorems</summary>

- [zeros_eq_zero](lean/ShortestCycleCover/ProjectedA.lean#L5) — `q.support e=true`
- [zero_repair_account](lean/ShortestCycleCover/ProjectedA.lean#L26) — `∃ t : G.Flow, (∀ e, (∀ p ∈ ps, p.mask e=false) → t.support e=q.support e) ∧ ∀ p ∈ ps, p.realZeros D t+p.marked.toNat ≤ p.ceiling`
- [projectedA_count](lean/ShortestCycleCover/ProjectedA.lean#L68) — `let A := coverA F ef t full (A.real D).project.length+G.size D+G.size (fun e => D e && !F e)+G.size F = 2*G.m+2*zeros (surviving F D) t`
- [projectedA_budget](lean/ShortestCycleCover/ProjectedA.lean#L82) — `∃ A : (G.core D).Cover, (∀ i, A.multiplicity i ≤ 2+(F ((G.realEdges D).get i)).toNat) ∧ A.length+G.size D+G.size (fun e => D e && !F e)+G.size F+ 2*(ps.filter ZeroBudget.marked).length ≤ 2*G.m+2*nsum ps ZeroBudget.ceiling`

</details>

<details>
<summary>ProjectedB · 6 theorems</summary>

- [zero_closes_node](lean/ShortestCycleCover/ProjectedB.lean#L7) — `Q.closedGroup R (nodeSet (Q:=Q) [v])`
- [retain_group](lean/ShortestCycleCover/ProjectedB.lean#L26) — `Nonempty (Retained T j t lift.bit g)`
- [projected_palette_bonus](lean/ShortestCycleCover/ProjectedB.lean#L49) — `∃ B : (H.core D).Cover, (∀ i, let e := (H.realEdges D).get i B.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (shuffle j (label q e))) ∧ B.length+nsum (gs.filter (fun g => z.graph.untouchedGroup T g.vertices)) (OriginalDiscount.credit j)+3*bonus.toNat ≤ (H.core D).m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*(z.graph.representatives T).length`
- [projected_palette](lean/ShortestCycleCover/ProjectedB.lean#L110) — `∃ B : (H.core D).Cover, (∀ i, let e := (H.realEdges D).get i B.multiplicity i ≤ if F e then 2 else exteriorMultiplicity (shuffle j (label q e))) ∧ B.length+nsum (gs.filter (fun g => z.graph.untouchedGroup T g.vertices)) (OriginalDiscount.credit j) ≤ (H.core D).m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*(z.graph.representatives T).length`
- [core_size_partition](lean/ShortestCycleCover/ProjectedB.lean#L121) — `(H.core D).m+H.size D=H.m`
- [projected_B](lean/ShortestCycleCover/ProjectedB.lean#L127) — `5*L+5*H.size D+H.size T+5*nsum gs OriginalDiscount.value≤ 5*(H.m+nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)+3*z.n)+10*extra.length`

</details>

<details>
<summary>ProjectedCovers · 6 theorems</summary>

- [nsum_indices](lean/ShortestCycleCover/ProjectedCovers.lean#L5) — `nsum (List.finRange xs.length) (fun i => f xs[i])=nsum xs f`
- [sum_filter](lean/ShortestCycleCover/ProjectedCovers.lean#L12) — `nsum (xs.filter p) f=nsum xs (fun x => if p x then f x else 0)`
- [project_real_even](lean/ShortestCycleCover/ProjectedCovers.lean#L31) — `(G.core D).Even (G.realMask D f)`
- [RealCover.project_length](lean/ShortestCycleCover/ProjectedCovers.lean#L68) — `C.project.length=nsum (G.realEdges D) (fun e => (C.a e).toNat+(C.b e).toNat+(C.c e).toNat)`
- [projection_loss](lean/ShortestCycleCover/ProjectedCovers.lean#L75) — `(C.real D).project.length+nsum (G.edges.filter D) C.multiplicity=C.length`
- [coverA_projection_loss](lean/ShortestCycleCover/ProjectedCovers.lean#L81) — `let A := coverA F ef q full (A.real D).project.length+G.size D+G.size (fun e => D e && !F e) ≤ A.length`

</details>

<details>
<summary>ProjectedFactors · 4 theorems</summary>

- [Split.project_odd](lean/ShortestCycleCover/ProjectedFactors.lean#L6) — `G.OddFiveAfter (fun e => f e.castSucc)`
- [Split.spanning](lean/ShortestCycleCover/ProjectedFactors.lean#L21) — `2 ≤ G.degree (fun e => f e.castSucc) v`
- [Expansion.real_edges](lean/ShortestCycleCover/ProjectedFactors.lean#L51) — `∃ embed : G.Edge → H.Edge, (∀ i j, embed i=embed j → i=j) ∧ (∀ f, H.Even f → G.Even (fun e => f (embed e))) ∧ (∀ f, H.OddFiveAfter f → G.OddFiveAfter (fun e => f (embed e))) ∧ (∀ f, H.Even f → (∀ v, 2 ≤ H.degree f v) → ∀ w, 2 ≤ G.degree (fun e => f (embed e)) w)`
- [spanning_factors](lean/ShortestCycleCover/ProjectedFactors.lean#L68) — `∃ (H : Graph) (D : Distribution H.Mask) (factor : H.Mask → G.Mask), (∀ M ∈ D.outcomes, G.Even (factor M) ∧ G.OddFiveAfter (factor M) ∧ ∀ v, 2 ≤ G.degree (factor M) v) ∧ (∀ e, D.mean (fun M => indicator (factor M e))=2/3) ∧ D.mean (fun M => (G.size (factor M):Rat))=2*(G.m:Rat)/3`

</details>

<details>
<summary>Projection · 3 theorems</summary>

- [group_from_incidence](lean/ShortestCycleCover/Projection.lean#L21) — `marked ≤ 5*(vs.length-1) ∧ nsum vs MergedVertex.lost+(vs.length-1) ≤ 3*(vs.length-1)`
- [repair_marked_pentagon](lean/ShortestCycleCover/Projection.lean#L60) — `∃ t : G.Flow, sameOutside C q t ∧ zeros (surviving C D) t=0`
- [factor_means](lean/ShortestCycleCover/Projection.lean#L82) — `D.mean (fun M => total G.edges (fun e => w e*indicator (!(M e))))=(2/3)*total G.edges w ∧ D.mean (fun M => total G.edges (fun e => extra e*indicator (M e)))=(1/3)*total G.edges extra`

</details>

<details>
<summary>PrunedDiscounts · 10 theorems</summary>

- [clean_vertex](lean/ShortestCycleCover/PrunedDiscounts.lean#L11) — `Q.degree T v=0`
- [untouched_membership](lean/ShortestCycleCover/PrunedDiscounts.lean#L15) — `Q.representative T w ∈ vs ↔ w ∈ vs`
- [untouched_cut](lean/ShortestCycleCover/PrunedDiscounts.lean#L24) — `(Q.collapse T).cut (nodeSet (Q:=Q) vs)=Q.cut (nodeSet (Q:=Q) vs)`
- [untouched_mask_degree](lean/ShortestCycleCover/PrunedDiscounts.lean#L28) — `(Q.collapse T).degree A v=Q.degree A v`
- [untouched_incident](lean/ShortestCycleCover/PrunedDiscounts.lean#L32) — `(Q.collapse T).incident v e=Q.incident v e`
- [part_boundary](lean/ShortestCycleCover/PrunedDiscounts.lean#L35) — `F e=false ∧ z.graph.incident v e=true`
- [missing_count](lean/ShortestCycleCover/PrunedDiscounts.lean#L51) — `(missingFlag cs j a).toNat=nsum cs (fun b => (decide (shuffle j b=a)).toNat)`
- [missing_closed](lean/ShortestCycleCover/PrunedDiscounts.lean#L56) — `(z.graph.collapse T).closedGroup (colorEdges t a) (nodeSet (Q:=z.graph) vs)`
- [six_start_two](lean/ShortestCycleCover/PrunedDiscounts.lean#L79) — `(z.graph.collapse T).degree (colorEdges (projectFlow (G:=z.graph) T (paintInterior z q j)) a) v≤2`
- [six_keep_or_reserve](lean/ShortestCycleCover/PrunedDiscounts.lean#L99) — `(z.graph.collapse T).degree (colorEdges t redColor) v=0 ∨ (z.graph.collapse T).degree (colorEdges t greenColor) v=0 ∨ usedOn (z.part v) lift.bit+1≤H.size (z.part v)/2`

</details>

<details>
<summary>Published · 8 theorems</summary>

- [total_strict](lean/ShortestCycleCover/Published.lean#L5) — `total xs f < total xs g`
- [Distribution.on_face](lean/ShortestCycleCover/Published.lean#L18) — `f x=c`
- [Distribution.nonempty](lean/ShortestCycleCover/Published.lean#L31) — `∃ x, x ∈ d.outcomes`
- [complement_degree](lean/ShortestCycleCover/Published.lean#L41) — `G.degree (complement M) v + G.degree M v = G.degree (fun _ => true) v`
- [crossing_mean](lean/ShortestCycleCover/Published.lean#L48) — `D.mean (fun M => (G.crossing M S : Rat)) = total G.edges (fun e => indicator (G.cut S e) * y e)`
- [tight_cut_factors](lean/ShortestCycleCover/Published.lean#L56) — `G.OddFiveAfter (complement M)`
- [uniform_factors](lean/ShortestCycleCover/Published.lean#L81) — `∃ D : Distribution G.Mask, (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧ ∀ e, D.mean (fun M => indicator (M e))=1/3`
- [no_isolated_pentagons](lean/ShortestCycleCover/Published.lean#L127) — `∃ C : G.Cover, 9*C.length ≤ 14*G.m`

</details>

<details>
<summary>PublishedPairs · 4 theorems</summary>

- [FactorQuotient.distinct_parts](lean/ShortestCycleCover/PublishedPairs.lean#L25) — `i=j`
- [FactorQuotient.selected_perm](lean/ShortestCycleCover/PublishedPairs.lean#L33) — `(((List.finRange z.n).filter (selectedNode z ns)).map z.part).Perm ns`
- [PublishedPairs.figure](lean/ShortestCycleCover/PublishedPairs.lean#L45) — `∃ gs : List (OriginalDiscount z data.q), gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices) ∧ (∀ g ∈ gs,∀ v ∈ g.vertices,¬H.IsolatedPentagon (z.part v)) ∧ let A := coverA F ef data.q data.exterior let Z := ns.filter (fun P => decide (zeros P data.q=0)) 3*(A.length+2*Z.length)+6*(H.m+nsum (List.finRange z.n) (fun v => H.size (z.part v)/2)+3*z.n)≤ 14*H.m+6*ns.length+6*nsum gs OriginalDiscount.value`
- [LukotkaPairedFlow.figure](lean/ShortestCycleCover/PublishedPairs.lean#L179) — `LukotkaFigure where table H F ef c br reg odd z ns nd valid`

</details>

<details>
<summary>QuotientPalette · 5 theorems</summary>

- [QuotientVertices.color_bound](lean/ShortestCycleCover/QuotientPalette.lean#L23) — `Q.size (colorEdges g a)+(Q.vertices.filter (t.absent q a)).length+1 ≤ (Q.vertices.filter t.active).length`
- [palette_full](lean/ShortestCycleCover/QuotientPalette.lean#L49) — `(palette q i).support e=true`
- [pruned_full](lean/ShortestCycleCover/QuotientPalette.lean#L57) — `g.support e=true`
- [QuotientVertices.palette_absence](lean/ShortestCycleCover/QuotientPalette.lean#L62) — `nsum (List.finRange 6) (fun i => (Q.vertices.filter (t.absent (palette q i) a)).length) = 4*(Q.vertices.filter t.omitted).length`
- [EarSchedule.forest_cover](lean/ShortestCycleCover/QuotientPalette.lean#L86) — `∃ C : G.Cover, C.length+3 ≤ G.m+3*k+d+(ears.map (fun C => G.size C/2)).sum`

</details>

<details>
<summary>RankReserves · 2 theorems</summary>

- [roots_rank](lean/ShortestCycleCover/RankReserves.lean#L9) — `Q.rankByRoots (Q.rankRoot T sel)+(Q.representatives T).length=Q.n`
- [marked_rank_and_touched](lean/ShortestCycleCover/RankReserves.lean#L37) — `let r := Q.n-(Q.representatives T).length Q.size T≤5*r ∧ (Q.vertices.filter (fun v => Q.touched T v && !sel v)).length≤r`

</details>

<details>
<summary>RatTools · 12 theorems</summary>

- [total_nil](lean/ShortestCycleCover/RatTools.lean#L9) — `total [] f = 0`
- [total_cons](lean/ShortestCycleCover/RatTools.lean#L10) — `total (x :: xs) f = f x + total xs f`
- [total_mono](lean/ShortestCycleCover/RatTools.lean#L13) — `total xs f ≤ total xs g`
- [total_add](lean/ShortestCycleCover/RatTools.lean#L23) — `total xs (fun x => f x + g x) = total xs f + total xs g`
- [total_scale](lean/ShortestCycleCover/RatTools.lean#L29) — `total xs (fun x => c * f x) = c * total xs f`
- [total_const](lean/ShortestCycleCover/RatTools.lean#L35) — `total xs (fun _ => c) = (xs.length : Rat) * c`
- [mono](lean/ShortestCycleCover/RatTools.lean#L52) — `d.mean f ≤ d.mean g`
- [const](lean/ShortestCycleCover/RatTools.lean#L58) — `d.mean (fun _ => c) = c`
- [add](lean/ShortestCycleCover/RatTools.lean#L63) — `d.mean (fun x => f x + g x) = d.mean f + d.mean g`
- [scale](lean/ShortestCycleCover/RatTools.lean#L69) — `d.mean (fun x => c * f x) = c * d.mean f`
- [sum](lean/ShortestCycleCover/RatTools.lean#L75) — `d.mean (fun x => total xs (fun b => f b x)) = total xs (fun b => d.mean (f b))`
- [cube_lt_eight_pow_two](lean/ShortestCycleCover/RatTools.lean#L83) — `k^3 < 8 * 2^k`

</details>

<details>
<summary>ReserveCounts · 7 theorems</summary>

- [at_most_one](lean/ShortestCycleCover/ReserveCounts.lean#L5) — `nsum ls (fun x => (pick x).toNat)≤1`
- [disjoint_load](lean/ShortestCycleCover/ReserveCounts.lean#L17) — `nsum gs (fun g => (take g && decide (v ∈ nodes g)).toNat)≤1`
- [hit_groups](lean/ShortestCycleCover/ReserveCounts.lean#L26) — `(gs.filter take).length≤((List.finRange m).filter flag).length`
- [singleton_savings](lean/ShortestCycleCover/ReserveCounts.lean#L45) — `nsum (List.finRange m) cost+(gs.filter take).length≤nsum (List.finRange m) cap`
- [lost_credits](lean/ShortestCycleCover/ReserveCounts.lean#L58) — `nsum (gs.filter (fun g => !z.graph.untouchedGroup T g.vertices)) OriginalDiscount.value≤ 2*(z.graph.vertices.filter (fun v => z.graph.touched T v && !sel v)).length`
- [forest_charges](lean/ShortestCycleCover/ReserveCounts.lean#L72) — `Q.size R+(gs.filter take).length≤(Q.vertices.filter active).length`
- [forest_charges_bonus](lean/ShortestCycleCover/ReserveCounts.lean#L90) — `Q.size R+(gs.filter take).length+bonus.toNat≤(Q.vertices.filter active).length`

</details>

<details>
<summary>RingFamily · 13 theorems</summary>

- [ordered_pentagons](lean/ShortestCycleCover/RingFamily.lean#L17) — `Nonempty (RingFamily G)`
- [RingFamily.iso](lean/ShortestCycleCover/RingFamily.lean#L33) — `G.IsolatedPentagon (f.mask p)`
- [RingFamily.mask_inj](lean/ShortestCycleCover/RingFamily.lean#L36) — `p=q`
- [RingFamily.node_inj](lean/ShortestCycleCover/RingFamily.lean#L51) — `(p,i)=(q,j)`
- [RingFamily.owner_spec](lean/ShortestCycleCover/RingFamily.lean#L63) — `f.owner v=some (p,i) ↔ (f.ring p).node i=v`
- [RingFamily.owner_node](lean/ShortestCycleCover/RingFamily.lean#L78) — `f.owner ((f.ring p).node i)=some (p,i)`
- [RingFamily.owner_region](lean/ShortestCycleCover/RingFamily.lean#L81) — `G.pentagonRegion ((List.finRange f.n).map f.mask) v=(f.owner v).isSome`
- [RingFamily.rim_index](lean/ShortestCycleCover/RingFamily.lean#L98) — `f.rimIndex p ((f.ring p).edge i)=i`
- [RingFamily.kind_symm](lean/ShortestCycleCover/RingFamily.lean#L113) — `f.kind e u v=f.kind e v u`
- [RingFamily.shape_across](lean/ShortestCycleCover/RingFamily.lean#L121) — `f.shape e=f.kind e a b`
- [RingFamily.rim_shape](lean/ShortestCycleCover/RingFamily.lean#L125) — `f.shape ((f.ring p).edge i)=.rim p i`
- [RingFamily.far_other](lean/ShortestCycleCover/RingFamily.lean#L129) — `p≠q`
- [RingFamily.port_shape](lean/ShortestCycleCover/RingFamily.lean#L134) — `f.shape ((f.ports p).port i)= (if (f.owner ((f.ports p).far i)).isSome then .link else .spoke p i ((f.ports p).far i))`

</details>

<details>
<summary>RingSpokes · 6 theorems</summary>

- [pentagon_steps](lean/ShortestCycleCover/RingSpokes.lean#L12) — `(∀ i : Fin 5, next5 (prev i)=i ∧ prev (next5 i)=i ∧ i≠prev i ∧ i≠next5 i) ∧ (∀ i j : Fin 5, i≠j → ¬Adjacent5 i j → ∃ k : Fin 5, k≠i ∧ k≠j ∧ Adjacent5 i k ∧ Adjacent5 k j) ∧ (∀ i j : Fin 5, i≠j → ¬Adjacent5 i j → ∃ a b : Fin 5, [i,a,b,j].Nodup ∧ Adjacent5 i a ∧ Adjacent5 a b ∧ Adjacent5 b j)`
- [Across.crosses_star](lean/ShortestCycleCover/RingSpokes.lean#L18) — `G.endParity a e=true`
- [PentagonRing.node_ne](lean/ShortestCycleCover/RingSpokes.lean#L21) — `r.node i≠r.node j`
- [PentagonRing.adj_edge](lean/ShortestCycleCover/RingSpokes.lean#L24) — `∃ e, C e=true ∧ G.Across e (r.node i) (r.node j)`
- [PentagonRing.rim_ports](lean/ShortestCycleCover/RingSpokes.lean#L37) — `Nonempty (RimPorts r)`
- [RimPorts.outside](lean/ShortestCycleCover/RingSpokes.lean#L80) — `G.verticesOf C (s.far i)=false`

</details>

<details>
<summary>SelectedRepairs · 1 theorem</summary>

- [selected_projection_A](lean/ShortestCycleCover/SelectedRepairs.lean#L9) — `let A := coverA F even data.q data.exterior ∃ B : (G.core D).Cover, (∀ i, B.multiplicity i ≤ 2+(F ((G.realEdges D).get i)).toNat) ∧ B.length+G.size D+G.size (fun e => D e && !F e)+2*ps.length ≤ A.length+2*(ps.filter (fun P => decide (zeros P data.q=0))).length`

</details>

<details>
<summary>ShortNeighbors · 7 theorems</summary>

- [Across.reverse](lean/ShortestCycleCover/ShortNeighbors.lean#L6) — `G.Across e b a`
- [Across.ends](lean/ShortestCycleCover/ShortNeighbors.lean#L8) — `G.tail e ∈ vs ∧ G.head e ∈ vs`
- [Across.two_ends](lean/ShortestCycleCover/ShortNeighbors.lean#L12) — `(a=x ∧ b=y) ∨ (a=y ∧ b=x)`
- [distinct_parallel](lean/ShortestCycleCover/ShortNeighbors.lean#L16) — `e=f`
- [no_triangle](lean/ShortestCycleCover/ShortNeighbors.lean#L27) — `False`
- [perm_of_full_subset](lean/ShortestCycleCover/ShortNeighbors.lean#L44) — `ls.Perm xs`
- [third_edge](lean/ShortestCycleCover/ShortNeighbors.lean#L56) — `∃ e, es.Perm [e,a,b] ∧ e≠a ∧ e≠b`

</details>

<details>
<summary>SmallCircuitAccounts · 6 theorems</summary>

- [FactorQuotient.matching_is_order](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L9) — `z.graph.degree (complement F) i=H.size (z.part i)`
- [FactorQuotient.no_short_odd](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L16) — `H.size (z.part i)≠1 ∧ H.size (z.part i)≠3`
- [color_incidences](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L33) — `let d := fun a => z.graph.degree (matchingColor (H:=H) F q a) v d redColor+d greenColor+d blueColor=z.graph.degree (complement F) v ∧ (d redColor+d greenColor)%2=0 ∧ (d redColor+d blueColor)%2=0`
- [singleton_missing](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L60) — `∀ e,z.graph.cut (nodeSet (Q:=z.graph) [v]) e=true → label q e≠a`
- [no_missing_incidence](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L75) — `z.graph.degree (matchingColor (H:=H) F q a) v=0`
- [short_discount](lean/ShortestCycleCover/SmallCircuitAccounts.lean#L91) — `∃ g : OriginalDiscount z data.q, g.vertices=[v] ∧ (if H.size (z.part v)=2 then 2 else 1)≤g.value`

</details>

<details>
<summary>Smoothing · 11 theorems</summary>

- [mem_keep](lean/ShortestCycleCover/Smoothing.lean#L28) — `i ∈ a.keep ↔ i≠a.edge`
- [get_index](lean/ShortestCycleCover/Smoothing.lean#L33) — `a.keep.get (a.index i h)=i`
- [get_ne](lean/ShortestCycleCover/Smoothing.lean#L35) — `a.keep.get i≠a.edge`
- [index_get](lean/ShortestCycleCover/Smoothing.lean#L37) — `a.index (a.keep.get i) (a.get_ne i)=i`
- [partition](lean/ShortestCycleCover/Smoothing.lean#L40) — `nsum G.edges f=nsum a.graph.edges (fun i => f (a.keep.get i))+f a.edge`
- [counts](lean/ShortestCycleCover/Smoothing.lean#L50) — `a.graph.m+1=G.m`
- [incidences_edge](lean/ShortestCycleCover/Smoothing.lean#L54) — `G.incidences v a.edge=(decide (a.low=v)).toNat+(decide (a.far=v)).toNat`
- [remaining](lean/ShortestCycleCover/Smoothing.lean#L58) — `nsum a.graph.edges (fun i => G.incidences a.low (a.keep.get i))= if a.low=a.far then 0 else 1`
- [single_unit](lean/ShortestCycleCover/Smoothing.lean#L65) — `∃ j, ∀ i, f i=if j=i then 1 else 0`
- [mate](lean/ShortestCycleCover/Smoothing.lean#L82) — `∃ j : a.graph.Edge, ∀ i, G.incidences a.low (a.keep.get i)=if j=i then 1 else 0`
- [bridgeless](lean/ShortestCycleCover/Smoothing.lean#L87) — `a.graph.Bridgeless`

</details>

<details>
<summary>SmoothingCover · 3 theorems</summary>

- [option_account](lean/ShortestCycleCover/SmoothingCover.lean#L15) — `nsum xs (fun x => ((route x).map f).getD 1)+(xs.filterMap route).length= nsum (xs.filterMap route) f+xs.length`
- [restore](lean/ShortestCycleCover/SmoothingCover.lean#L25) — `∃ ys : List a.graph.Edge, ys.length≤extra.length+1 ∧ ∀ C : a.graph.Cover, ∃ B : G.Cover, multiplicityCost B extra+ys.length=multiplicityCost C ys+extra.length+1`
- [smooth_at](lean/ShortestCycleCover/SmoothingCover.lean#L74) — `Nonempty (Smoothing G)`

</details>

<details>
<summary>SmoothingDegree · 6 theorems</summary>

- [lift_degree](lean/ShortestCycleCover/SmoothingDegree.lean#L14) — `G.degree (a.bitLift f b) v=a.residual f v+b.toNat*G.incidences v a.edge`
- [reindexed](lean/ShortestCycleCover/SmoothingDegree.lean#L25) — `a.graph.degree f v=(if a.far=v then a.residual f a.low else 0)+ (if a.low=v then 0 else a.residual f v)`
- [full_degrees](lean/ShortestCycleCover/SmoothingDegree.lean#L43) — `a.graph.wholeDegree v=if a.low=v then 0 else G.wholeDegree v`
- [restore_even](lean/ShortestCycleCover/SmoothingDegree.lean#L55) — `G.Even (a.bitLift f b)`
- [residual_mate](lean/ShortestCycleCover/SmoothingDegree.lean#L69) — `a.residual f a.low=(f j).toNat`
- [residual_loop](lean/ShortestCycleCover/SmoothingDegree.lean#L75) — `a.residual f a.low=0`

</details>

<details>
<summary>SplitChoice · 6 theorems</summary>

- [incident_exists](lean/ShortestCycleCover/SplitChoice.lean#L10) — `∃ e, f e=true ∧ G.incident v e=true`
- [cut_at_incident](lean/ShortestCycleCover/SplitChoice.lean#L24) — `G.cut S e=(S v ^^ S (G.otherEnd v e))`
- [two_points](lean/ShortestCycleCover/SplitChoice.lean#L31) — `nsum (List.finRange n) (fun i => if i=e ∨ i=a then value i else 0)=value e+value a`
- [another_on_cut](lean/ShortestCycleCover/SplitChoice.lean#L39) — `∃ a, a≠e ∧ G.cut S a=true`
- [degree_two_witness](lean/ShortestCycleCover/SplitChoice.lean#L56) — `∃ f : G.Mask, G.Even f ∧ G.degree f v=2`
- [split_choice](lean/ShortestCycleCover/SplitChoice.lean#L125) — `∃ s : G.Split, s.vertex=v ∧ s.moved (fun _ => true)=2 ∧ s.graph.Bridgeless`

</details>

<details>
<summary>Subdivision · 7 theorems</summary>

- [nsum_last](lean/ShortestCycleCover/Subdivision.lean#L14) — `nsum (List.finRange (n+1)) f=nsum (List.finRange n) (fun i => f i.castSucc)+f (Fin.last n)`
- [subdivision_degrees](lean/ShortestCycleCover/Subdivision.lean#L21) — `(∀ v, (G.subdivide e).degree (prolong e F) v.castSucc=G.degree F v) ∧ (G.subdivide e).degree (prolong e F) (Fin.last G.n)=2*(F e).toNat`
- [subdivision_even](lean/ShortestCycleCover/Subdivision.lean#L55) — `(G.subdivide e).Even (prolong e F)`
- [Cover.subdivision_length](lean/ShortestCycleCover/Subdivision.lean#L70) — `(C.subdivide e).length=C.length+C.multiplicity e`
- [matching_palette_cost](lean/ShortestCycleCover/Subdivision.lean#L78) — `nsum (List.finRange 6) (fun i => exteriorMultiplicity (shuffle i (x,y)))=12`
- [pruned_palette_cost](lean/ShortestCycleCover/Subdivision.lean#L84) — `nsum (List.finRange 6) (fun i => exteriorMultiplicity (label (out i) e)) ≤ 12`
- [subdivision_budget](lean/ShortestCycleCover/Subdivision.lean#L100) — `D.mean A ≤ 8/3 ∧ (1/3)*D.mean A+(2/3)*D.mean B ≤ 20/9`

</details>

<details>
<summary>ThreadClasses · 11 theorems</summary>

- [threadRoot_link](lean/ShortestCycleCover/ThreadClasses.lean#L20) — `G.ThreadLink (G.threadRoot e) e`
- [threadRoot_eq](lean/ShortestCycleCover/ThreadClasses.lean#L23) — `G.threadRoot a=G.threadRoot b`
- [threadRoot_id](lean/ShortestCycleCover/ThreadClasses.lean#L26) — `G.threadRoot (G.threadRoot e)=G.threadRoot e`
- [thread_value](lean/ShortestCycleCover/ThreadClasses.lean#L29) — `f a=f b`
- [root_present](lean/ShortestCycleCover/ThreadClasses.lean#L45) — `G.threadRoot e ∈ G.threadRoots C`
- [root_properties](lean/ShortestCycleCover/ThreadClasses.lean#L50) — `G.threadRoot a=a ∧ C a=true`
- [threadCell_positive](lean/ShortestCycleCover/ThreadClasses.lean#L56) — `0<G.size (G.threadCell C a)`
- [threadCell_low_degree](lean/ShortestCycleCover/ThreadClasses.lean#L61) — `G.degree (G.threadCell C a) v%2=0`
- [sum_cells_degree](lean/ShortestCycleCover/ThreadClasses.lean#L77) — `nsum (G.threadRoots C) (fun a => G.degree (G.threadCell C a) v)=G.degree C v`
- [total_degree](lean/ShortestCycleCover/ThreadClasses.lean#L90) — `nsum G.vertices (G.degree F)=2*G.size F`
- [thread_count](lean/ShortestCycleCover/ThreadClasses.lean#L98) — `(G.threadRoots C).length ≤ G.highCount`

</details>

<details>
<summary>ThreadFlows · 13 theorems</summary>

- [zero_class](lean/ShortestCycleCover/ThreadFlows.lean#L10) — `zeros C q=classCount C q (false,false)`
- [classes_sum](lean/ShortestCycleCover/ThreadFlows.lean#L17) — `classCount C q (false,false)+classCount C q (false,true)+classCount C q (true,false)+ classCount C q (true,true)=G.size C`
- [circuit_even](lean/ShortestCycleCover/ThreadFlows.lean#L25) — `G.Even C`
- [flip_even](lean/ShortestCycleCover/ThreadFlows.lean#L31) — `G.Even (flipBit f C b)`
- [translate_outside](lean/ShortestCycleCover/ThreadFlows.lean#L37) — `sameOutside C q (translate q C ec a)`
- [translate_zeros](lean/ShortestCycleCover/ThreadFlows.lean#L42) — `zeros C (translate q C ec a)=classCount C q a`
- [minimum_zeros](lean/ShortestCycleCover/ThreadFlows.lean#L53) — `∃ t, MinimizesZeros C q t`
- [class_minimum](lean/ShortestCycleCover/ThreadFlows.lean#L58) — `zeros C t ≤ classCount C s a`
- [admissible_range](lean/ShortestCycleCover/ThreadFlows.lean#L64) — `zeros C t ≤ zeros C s ∧ zeros C s + 3*zeros C t ≤ G.size C`
- [lift_zero_bounds](lean/ShortestCycleCover/ThreadFlows.lean#L77) — `zeros (G:=G.collapse P) (surviving C P) a ≤ zeros C g ∧ zeros C g ≤ zeros (G:=G.collapse P) (surviving C P) a+G.size P`
- [restore](lean/ShortestCycleCover/ThreadFlows.lean#L93) — `∃ g : G.Flow, sameOutside C q g ∧ zeros (G:=G.collapse P) (surviving C P) a ≤ zeros C g ∧ zeros C g ≤ zeros (G:=G.collapse P) (surviving C P) a+G.size P`
- [contraction_alternative](lean/ShortestCycleCover/ThreadFlows.lean#L107) — `G.size C ≤ 4*G.size P+(G.size C-4*zeros C t) ∨ w ≤ G.size P+(G.size C-4*zeros C t)`
- [terminal_missing](lean/ShortestCycleCover/ThreadFlows.lean#L127) — `∃ s : G.Flow, sameOutside C q s ∧ zeros C s=0`

</details>

<details>
<summary>ThreadGeometry · 3 theorems</summary>

- [alongThread_bit](lean/ShortestCycleCover/ThreadGeometry.lean#L13) — `f a=f b`
- [alongThread_label](lean/ShortestCycleCover/ThreadGeometry.lean#L30) — `label q a=label q b`
- [local_thread_saving](lean/ShortestCycleCover/ThreadGeometry.lean#L49) — `∃ t : G.Flow, sameOutside C q t ∧ 4*zeros C t*LogSaving.K plan.j+G.size C ≤ G.size C*LogSaving.K plan.j`

</details>

<details>
<summary>ThreadSwitch · 5 theorems</summary>

- [threadPrefix_left](lean/ShortestCycleCover/ThreadSwitch.lean#L18) — `surviving C (G.threadPrefix C ls) e=(C e && decide (G.threadRoot e ∈ ls))`
- [surviving_class_value](lean/ShortestCycleCover/ThreadSwitch.lean#L22) — `label q a=label q b`
- [erase_prefix_size](lean/ShortestCycleCover/ThreadSwitch.lean#L49) — `G.size (G.threadPrefix C (ls.erase a))=G.size (G.threadPrefix C ls)+G.size (G.threadCell C a)`
- [least_class](lean/ShortestCycleCover/ThreadSwitch.lean#L60) — `∃ a ∈ ls, ∀ b ∈ ls, G.size (G.threadCell C a) ≤ G.size (G.threadCell C b)`
- [switch_gap](lean/ShortestCycleCover/ThreadSwitch.lean#L66) — `let R := G.threadPrefix C ls let Δ := G.size C-4*zeros C t G.size C ≤ 4*G.size R+Δ ∨ G.size (G.threadCell C a) ≤ G.size R+Δ`

</details>

<details>
<summary>TiltCover · 10 theorems</summary>

- [total_map](lean/ShortestCycleCover/TiltCover.lean#L5) — `total (xs.map f) g=total xs (fun x => g (f x))`
- [total_append](lean/ShortestCycleCover/TiltCover.lean#L8) — `total (xs++ys) f=total xs f+total ys f`
- [total_flatMap](lean/ShortestCycleCover/TiltCover.lean#L14) — `total (xs.flatMap f) g=total xs (fun a => total (f a) g)`
- [total_replicate](lean/ShortestCycleCover/TiltCover.lean#L20) — `total (List.replicate n a) f=(n:Rat)*f a`
- [total_indicator](lean/ShortestCycleCover/TiltCover.lean#L26) — `total xs (fun x => Graph.indicator (f x))=((xs.filter f).length:Rat)`
- [TiltLayout.total_spokes](lean/ShortestCycleCover/TiltCover.lean#L73) — `total t.pentagons t.spokeWeight = (5/3)*(t.pentagons.length:Rat)-(4/15)*t.interPentagon`
- [TiltLayout.center_count](lean/ShortestCycleCover/TiltCover.lean#L92) — `t.pentagons.length ≤ 11*(t.pentagons.filter t.center).length+2*t.interPentagon+4*t.outsideOutside`
- [TiltLayout.mean](lean/ShortestCycleCover/TiltCover.lean#L100) — `total t.pentagons (fun P => D.mean (fun M => indicator (selects P M))) ≤ (t.pentagons.length:Rat)/6-(t.interPentagon:Rat)/15-((t.pentagons.filter t.center).length:Rat)/30`
- [lukotka_mean](lean/ShortestCycleCover/TiltCover.lean#L130) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ 14*(G.m:Rat)/9+(2/3)*total ps (fun P => D.mean (fun M => indicator (selects P M)))`
- [cyclic_four_of_layout](lean/ShortestCycleCover/TiltCover.lean#L156) — `∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat)`

</details>

<details>
<summary>TiltMatching · 11 theorems</summary>

- [total_filter](lean/ShortestCycleCover/TiltMatching.lean#L6) — `total xs (fun x => f x * Graph.indicator (p x)) = total (xs.filter p) f`
- [total_perm](lean/ShortestCycleCover/TiltMatching.lean#L12) — `total xs f = total ys f`
- [nsum_perm](lean/ShortestCycleCover/TiltMatching.lean#L19) — `nsum xs f=nsum ys f`
- [WeightRole.floor](lean/ShortestCycleCover/TiltMatching.lean#L40) — `3 ≤ w.units`
- [star_sum](lean/ShortestCycleCover/TiltMatching.lean#L59) — `total v.star weight=1`
- [tilted_distribution](lean/ShortestCycleCover/TiltMatching.lean#L81) — `let y := fun e => Cubic.weight (role e) ∃ D : Distribution G.Mask, (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧ ∀ e, D.mean (fun M => indicator (M e))=y e`
- [selects_iff](lean/ShortestCycleCover/TiltMatching.lean#L118) — `selects P M=true ↔ ∀ e, P e=true → M e=false`
- [crossing_star](lean/ShortestCycleCover/TiltMatching.lean#L122) — `G.degree M v=nsum (G.edges.filter (G.endParity v)) (fun e => (M e).toNat)`
- [FiveSpokes.selected_port](lean/ShortestCycleCover/TiltMatching.lean#L144) — `M (s.port i)=true`
- [FiveSpokes.cross_count](lean/ShortestCycleCover/TiltMatching.lean#L155) — `G.crossing M s.side=nsum (List.finRange 5) (fun i => (M (s.port i)).toNat)`
- [FiveSpokes.probability](lean/ShortestCycleCover/TiltMatching.lean#L165) — `let π := D.mean (fun M => indicator (selects P M)) (∀ i, π ≤ y (s.port i)) ∧ 4*π+1 ≤ total (List.finRange 5) (fun i => y (s.port i))`

</details>

<details>
<summary>WholeLog · 5 theorems</summary>

- [repair_all_circuits](lean/ShortestCycleCover/WholeLog.lean#L7) — `∃ t : G.Flow, sameOutside F q t ∧ 4*zeros F t*LogSaving.K G.highCount+G.size F ≤ G.size F*LogSaving.K G.highCount`
- [logarithmic_high](lean/ShortestCycleCover/WholeLog.lean#L41) — `∃ C : G.Cover, IsShortest C ∧ let k := 5*G.m-3*C.length 2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18)`
- [logarithmic_no_isolates](lean/ShortestCycleCover/WholeLog.lean#L83) — `∃ C : G.Cover, IsShortest C ∧ let k := 5*G.m-3*C.length 2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18)`
- [logarithmic_bound](lean/ShortestCycleCover/WholeLog.lean#L99) — `∃ C : G.Cover, IsShortest C ∧ let k := 5*G.m-3*C.length 2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18)`
- [logarithmic_saving](lean/ShortestCycleCover/WholeLog.lean#L110) — `∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧ 2≤k ∧ 2*G.m ≤ k*2^(4*k-6) ∧ G.m^3 < 2^(13*k-18) ∧ (2≤G.m → G.m.log2+6 ≤ 4*k+(G.m.log2+1).log2)`

</details>

