# Track 155, Round 1 — Lean audit

The project proves every one of the 41 finite cubic rows in [the exact verifier](verify_r1.py), the local-planarity bounds in §6, and the five quartic/cubic pairs and two cube-root bounds in §7. The claims concern finite simple graphs and use the explicit geometric hypotheses below. Historical priority and literature comparisons are outside the kernel check.

## Hypotheses the referee supplies

- **Finite drawings.** Vertices are indexed by `Fin n`. An edge label has a two-vertex endpoint mask. Distinct edge labels have different masks. A symmetric, irreflexive Boolean relation counts an unordered edge pair once and requires disjoint endpoints. `DrawingSemantics` gives the counts of each presentation and membership for every vertex mask and every duplicate-free subset of its surviving edges. `restrictDrawing` also constructs the literal restricted presentation, compressing vertex labels. `hereditary_semantics` turns closure of a family of actual presentations into the interface. [Drawing model](lean/CrossingVariants/DrawingModel.lean) · [Literal restrictions and bipartite closure](lean/CrossingVariants/Hereditary.lean)
- **Five weak variants.** The relation counts independently odd edge pairs. The all-order lines are `m−3n` on all hosts and `m−2n` on bipartite hosts. A conflict-free cap suffices for either unit-slope line. `five_weak_rows` quantifies over `ocrMinus`, `ocr`, `pcrMinus`, `pcr`, and `crMinus`. The generic transfer uses a comparison with an attaining drawing. `five_weak_measured_rows` discharges that comparison from the actual crossing multiplicities and the definition of the independently odd relation. `five_weak_at_six` uses only the bipartite seed, sampling semantics and membership of the color cuts. `canonical_cuts` proves that membership for literal hereditary families. [Variant transfer](lean/CrossingVariants/Variants.lean) · [Cap deductions](lean/CrossingVariants/CapInputs.lean)
- **Stronger variants.** The starred relation uses the odd seed and the maximum-conflict-degree-one cap `4n`. The two-mark replay proves the line `2m−7n`. Both starred and positive odd numbers use the explicit comparison with this admissible relation. Positive pair crossing uses the published `4m−18n` line. The four-endpoint condition is required of every counted pair. [Base lines](lean/CrossingVariants/Seeds.lean)
- **Ordinary crossing classes.** Bipartite graphs use `3m−17n/2` and the degree-three cap `4n`. The Angelini route needs only the line. Triangle-free graphs use `2m−5n`, derivable from the planar and 1-plane caps `2n, 3n`. Their replay uses the 2-plane cap `4n`. Four-cycle-free graphs use `2m−65n/14`. Their replay additionally takes the published 2-plane cap in cubed form, `m³ ≤ (190125/3136)n³`, and proves the rounding to `3.929n`. Girth five uses `2m−61n/15`. Every seed applies also at orders 0, 1 and 2. A theorem with no cap parameter requires only its displayed line and semantics. [Seeds](lean/CrossingVariants/Seeds.lean) · [Per-row signatures](lean/CrossingVariants/Rows.lean)
- **Local planarity.** A witnessing drawing can differ from a minimum drawing. `LocalWitness` stores its edge count, the two edge incidences for every crossing, the per-edge cap and the comparison with the minimum. Its crossing list allows repetitions. Double counting proves `2X ≤ km`. For the small-planar results, membership in the applicable geometric drawing class and its published crossing upper bound enter through `SmallPlanarInput`. The three upper bounds at orders at least two are `(10/3)(n−2)`, `(33/5)(n−2)`, and `(11/2)(n−2)`. Simplicity handles the remaining orders. [Local witnesses and corollaries](lean/CrossingVariants/LocalDrawings.lean)
- **Geometric quartic.** `DiskStripConstruction` supplies an ordinary simple auxiliary graph with the computed number of split vertices and length-two paths, and its crossing number `Y ≤ 4(Δ−1)²X + (5/4)mΔ(Δ−1)²`. `PublishedGD` is the ordinary crossing lower bound with coefficient `648/17689` and density threshold `739/100`. The kernel derives the threshold for this auxiliary graph. It computes the block sizes, residual degrees and counts, proves finite Cauchy–Schwarz, proves uniqueness of a middle vertex after splitting a four-cycle-free relation, divides the bundle bound, and proves monotonicity on the full density half-lines. Relating the numerical witness to a plane drawing and instantiating the published ordinary crossing theorem are external. The four-cycle-free and girth-five applications use the same geometric theorem. [Path graph](lean/CrossingVariants/PathGraph.lean) · [Quartic proof](lean/CrossingVariants/Quartic.lean) · [Two external inputs](lean/CrossingVariants/GeometricInputs.lean)

## What the finite proof computes

The fair cut is the uniform sum over the complete duplicate-free list of all `2^n` colorings. A single edge survives with probability `1/2` and a conflict survives with probability `1/4`. Applying the bipartite line and then sampling proves `X ≥ 2m−8n` and the denominator 54 at density 6.

The ordering proof averages uniformly over edge permutations after deterministic vertex pruning. It splits shared foreign endpoints by induction. At a host vertex the conditional degree has the exact binomial law for any test function. Convex secants of the two kernels give equation (3). The replay proof constructs a greedy trace for any positive mark count and replays its actual triggers. The lattice proof uses integer degrees, rational slope with integral `qa`, the support inequality and the four-endpoint loss. Equation (7) holds for any positive rational anchor at or below the density threshold. [Ordering](lean/CrossingVariants/Ordering.lean) · [Marked trace](lean/CrossingVariants/TraceCounting.lean) · [Lattice rule](lean/CrossingVariants/LatticeRule.lean)

For the ordering certificates the source gives explicit candidate slopes rounded down and intercepts rounded up on a grid of width `10⁻¹²`. Lean verifies each candidate directly from the seed. It proves closed forms for both binomial expectations and encloses the powers by binary exponentiation on the `10⁻³⁶` grid. The largest conflict degree is 1655. None of the geometric or numerical conclusions depend on executing Python. Several finite-sum and finite-relation proofs were adapted from Track 151 and compiled locally. The package manifest has no external dependencies. [Rational certificate checker](lean/CrossingVariants/Numeric.lean)

## Headline theorems

For each cubic entry `d → D`, `n > 0` and `m ≥ dn` imply `X ≥ m³/(Dn²)`. All decimals in the tables are exact. Matching theorem names and `#print axioms` output appear below. The short bipartite-cut line is `weak_cut_line`. The explicit five-variant and two-variant packages are `five_weak_rows` and `both_starred_rows`.

| Class | Exact density and denominator |
|---|---|
| Five weak variants | 5 → 60.74999, 6 → 54, 10 → 45.54, 20 → 40.64, 50 → 39.29, 100 → 39.065 |
| Five weak variants, uncut | 10 → 48.03, 100 → 44.182 |
| Starred and positive odd | 7 → 40.11, 10 → 38.26, 100 → 36.196 |
| Positive pair | 9 → 33.983, 10 → 33.811, 100 → 32.693 |
| Bipartite, Angelini only | 4.25 → 18.06, 5.6 → 17.851, 10 → 17.168, 100 → 16.749 |
| Bipartite | 4.6875 → 16.4784, 5.7 → 16.4782, 10 → 16.036, 11 → 15.99, 100 → 15.723 |
| Triangle-free | 4.5 → 19.879, 6 → 19.594, 10 → 18.928, 100 → 18.369 |
| Triangle-free, replay | 100 → 18.45 |
| Four-cycle-free | 195/56 → 18.181, 3.926 → 18.179, 4.6 → 17.42, 5.5 → 17.177, 10 → 16.277, 100 → 15.797 |
| Girth at least five | 3.05 → 13.95321, 3.596 → 13.95182, 4.2 → 13.465, 4.48 → 13.421, 5 → 13.138, 10 → 12.401, 100 → 12.085 |

For the square-root results Lean proves the squared inequality `m² ≤ skn²`. The local statements include orders zero and one.

| Class | All integer k ≥ 4 | High-k coefficient and first k |
|---|---:|---|
| Bipartite | 8.2391 | 7.8615 at 1273 |
| Triangle-free | 9.797 | 9.1845 at 1089 |
| Four-cycle-free | 8.5885 | 7.8985 at 1267 |
| Girth at least five | 6.569 | 6.0425 at 1655 |

The next table gives the coefficient in `m ≤ cn`. Each applicable entry has a local-planarity theorem. `small_planar_comparisons` checks all eight strict improvements over the published radicals by cubing.

| Class | k | Using the Bekos bound | Using the Goetze bound |
|---|---:|---:|---:|
| Triangle-free | 3 | 5.0774 | 4.778 |
| Four-cycle-free | 2 | 3.92781 | — |
| Four-cycle-free | 3 | 4.8624 | 4.577 |
| Girth at least five | 2 | 3.59614 | — |
| Girth at least five | 3 | 4.48 | 4.2 |

`quartic_equation_eight` proves the density-dependent coefficient for every `m/n ≥ 4`. The following pairs apply on each entire listed half-line. The coefficients multiply `m⁴/n³` and `m³/n²`, respectively.

| Minimum density | Quartic | Cubic |
|---:|---:|---:|
| 25 | 1/395 | 5/79 |
| 30 | 1/328 | 15/164 |
| 40 | 1/280 | 1/7 |
| 50 | 1/262 | 25/131 |
| 100 | 3286747/784000000 | 3286747/7840000 |

`local_quartic_80` proves `m³ ≤ (395/2)kn³` for every integer `k ≥ 80`. `local_quartic_165` proves `m³ ≤ 164kn³` for every integer `k ≥ 165`. [Quartic certificates](lean/CrossingVariants/QuarticRows.lean) · [Cube-root inversion](lean/CrossingVariants/QuarticDensity.lean)

## Verification run

Lean 4.34.0, arm64 macOS, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. Wall times include Lake startup. The first command removed the previous build products. The final checker replayed all 39 project modules by prefix.

| Command in `lean/` | Wall time | Exit | Output |
|---|---:|---:|---|
| `lake clean` | 0.618735 s | 0 | No output |
| `lake build` | 286.744271 s | 0 | Build completed successfully (41 jobs). |
| `lake env lean Verify.lean` | 12.859816 s | 0 | 160 dependency printouts and the declaration audit below |
| `lake env leanchecker CrossingVariants` | 35.714628 s | 0 | No output |

The full `k=1655` girth-five theorem is included in both the build and replay. A separate cold-process check of its lower weight bound took 2.12 seconds, including Lake startup. All 41 Lean threshold/denominator pairs matched the independently executed `certificates()` in the supplied Python verifier. The complete unchanged `python3 -B verify_r1.py` run also ended with `41 pure-cubic certificates` and `PASS`.

The source scan covered all 40 Lean sources, including `Verify.lean`. Exit 1 is the ripgrep result for zero matches. Both output streams were empty.

```sh
rg -n --glob '*.lean' --glob '!.lake/**' '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' .
```

<details>
<summary>Exact output of lake env lean Verify.lean</summary>

```text
'CrossingVariants.compress_size' depends on axioms: [propext]
'CrossingVariants.compress_inj' depends on axioms: [propext]
'CrossingVariants.compress_disjoint' does not depend on any axioms
'CrossingVariants.bipartite_hereditary' depends on axioms: [propext]
'CrossingVariants.canonical_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.edgeCut_bipartite' depends on axioms: [propext]
'CrossingVariants.coloring_count' depends on axioms: [propext, Quot.sound]
'CrossingVariants.colorings_complete' depends on axioms: [propext, Quot.sound]
'CrossingVariants.colorings_distinct' depends on axioms: [propext, Quot.sound]
'CrossingVariants.fair_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.cut_character_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.cut_edge_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.cut_conflict_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.fair_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.prune_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.priority_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.pruning_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.order_average_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.vertex_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.exact_degree_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.vertex_bonus_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.ordering_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.ordering_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.reciprocal_binomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.sampled_weight_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.sampled_bonus_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.bounded_power_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.amplified_global_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.certified_ordering' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.DrawingSemantics.marked' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.gain_lattice_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.four_endpoint_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.lattice_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.final_vertex_sampling' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.zero_relation_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.cap_to_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.two_caps_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.weak_from_bipartite_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.triangle_from_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.weak_cut_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.five_weak_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.five_weak_at_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.weak_measure_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.weak_measurement_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.five_weak_measured_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.five_weak_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.both_starred_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_uncut_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_odd_uncut_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_star_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_star_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_star_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_pair_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_pair_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_pair_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_ang_17_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_ang_28_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_ang_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_ang_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_bi_75_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_bi_57_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_bi_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_bi_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_bi_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_tri_9_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_tri_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_tri_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_tri_replay_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_tri_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_195_56' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_1963_500' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_23_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_11_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_sq_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_61_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_899_250' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_21_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_112_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.row_gi_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_crossing_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.square_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.cube_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.affine_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_bi_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_bi_1273' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_tri_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_tri_1089' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_sq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_sq_1267' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_gi_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_gi_1655' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_tri_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_tri_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_sq_bekos_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_sq_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_sq_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_gi_bekos_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_gi_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.density_gi_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.small_planar_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.LocalWitness.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_tri_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_tri_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_sq_bekos_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_sq_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_sq_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_gi_bekos_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_gi_bekos_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_gi_goetze_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_bi_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_bi_1273' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_tri_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_tri_1089' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_sq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_sq_1267' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_gi_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_gi_1655' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_quartic_80' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.local_quartic_165' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.split_no_four_cycle' does not depend on any axioms
'CrossingVariants.wedges_length' depends on axioms: [propext]
'CrossingVariants.wedge_distinct' depends on axioms: [propext, Quot.sound]
'CrossingVariants.wedge_no_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.wedge_once' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_graph_edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_graph_vertex_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.block_wedge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.split_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.split_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.sum_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.split_path_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.split_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.divide_bundles' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.path_division' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_equation_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_density_80' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.quartic_density_165' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingVariants.geometric_headlines' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified 1912 project declarations and the logical dependencies of 1356 theorems.
```

</details>
