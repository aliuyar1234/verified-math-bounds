# Track 151 Lean audit

The project proves crossing-count inequalities for finite simple drawings with explicit geometric hypotheses. The strongest row gives `X ≥ (1/26.41971) m³/n²` when `m ≥ 772n` and `n > 0`. The two rows at densities 18 and 71 require the published slope-five line as their only graph inequality. The density-194 row also uses the published cap of seven.

The proof of each row applies to **every** drawing in the specified class. To read `X` as the crossing number of an abstract graph, use a minimum drawing with nonadjacent, at-most-once crossing pairs. That drawing's existence and the drawing constructions listed below remain external geometric inputs. No claim about research priority follows from a Lean build.

## Headline declarations

All names in the tables have namespace `CrossingLemma`. Decimal thresholds and denominators in the source are ratios of integers.

| Theorem | Minimum m/n | Denominator | Inputs |
|---|---:|---:|---|
| `cr_ge_inv_26_99_at_734` | 7.34 | 26.99 | Sparse geometry and refined five-plane geometry |
| `cr_ge_inv_26_98_at_7369` | 7.369 | 26.98 | Same inputs |
| `cr_ge_inv_26_96_at_757` | 7.57 | 26.96 | Same inputs |
| `cr_ge_inv_26_584_at_20` | 20 | 26.584 | Same inputs, then edge ordering |
| `cr_ge_inv_26_432_at_78` | 78 | 26.432 | Same inputs, then edge ordering |
| `cr_ge_inv_26_4212_at_309` | 309 | 26.4212 | Same inputs, then edge ordering |
| `cr_ge_inv_26_4199_at_463` | 463 | 26.4199 | Also uses vertex integrality |
| `cr_ge_inv_26_41971_at_772` | 772 | 26.41971 | Also uses vertex integrality |
| `cr_ge_inv_26_908_at_18` | 18 | 26.908 | Published line alone |
| `cr_ge_inv_26_692_at_71` | 71 | 26.692 | Published line alone |
| `cr_ge_inv_26_575_at_194` | 194 | 26.575 | Published line and published five-plane cap |

| Structural theorem | Conclusion |
|---|---|
| `weighted_two_plane` | A pentagram-free two-plane face ledger gives X ≥ 3e − 11(n−2). |
| `prtt_conjecture_5_7` | X ≥ (25/6)m − (35/2)(n−2) from the sparse drawing inputs. |
| `four_plane_deduction` | X ≥ 5m − (45/2)(n−2) from a sparse residual, its four-plane cap and deletion cost. |
| `simple_5_planar_440_63` | m ≤ 440(n−2)/63 from the enumeration-free BFKP allocation. |
| `simple_5_planar_160_23` | m ≤ 160(n−2)/23 from the refined allocation. |
| `weighted_5_plane_4613_16` | X ≥ (4613/16)m − 2000(n−2) from the weighted allocation. |

## What the caller must supply

* `DrawingSemantics S` gives each member a finite presentation. Each edge has two endpoints. The crossing relation is symmetric, has no loops, and relates only edges with disjoint endpoints. The presentation lists the vertex, edge and crossing counts. Its single closure field asserts that restricting to a vertex mask and any surviving set of distinct edges gives another drawing in the class with those counts. The public cubic statements take this ordinary representation. They do not ask for probability estimates, a good ordering, a successful deletion replay, an integrality improvement or a numerical coefficient.
* `SparseGeometry` supplies the published four-plane edge cap and a `SparseDrawingInput` on edge subdrawings of order at least three. In the low-edge case the input includes the published slope-7/3 line. In the dense case `BKPackingHypothesis` supplies the deletion counts, the two packing inequalities, the cost of the deletions and the crossing comparison for the auxiliary drawing. Its `TwoPlaneFaces` contains the Euler incidence counts, rail transfers and the geometric face classification. The pentagram exclusion and the transfer of the planar gadget to the actual hexagon are geometric obligations. `Hexagon.auxiliary_hexagon_insertion` independently checks the exact crossing counts in the rational-coordinate model.
* For the full-stack rows, `StructuralInputs.five` assigns a `FivePlane.BFKPHBlockHypothesis` to each five-plane edge subdrawing of order at least three. It supplies face incidence totals and an actual transfer ledger. `FivePlane.LocalAccount` names the terminal face configurations, the lower receipts justified by the BFKP wedge and side geometry, and the donor bound for each face. A saturated block supplies three actual groups, the shared-edge selection, the five-crossing capacity, and physical side and payment counts. The two-real-side case uses the stated BFKP geometric guarantee. The construction of these geometric ledgers for every plane drawing is outside the kernel proof.
* `FivePlane.BFKPHBlockHypothesis.crossingTotal` is the weighted input that controls surviving and credited lost crossings. The code counts transfers between faces once at either end and derives their cancellation. The raw per-face charge estimates supplied by the interface are stronger than a bare statement of Euler's formula. A referee applying the result must justify those estimates for the chosen drawing construction.

The report's geometric inputs are described in [R1 §§1–2](R1_REPORT.md) and [R2 §§3–5](R2_REPORT.md). The published-only statements have independent argument lists in [MainTheorems.lean](lean/CrossingLemma/MainTheorems.lean).

## What the kernel proves

* **Sampling and deletion.** `cylinder_probability` computes the exact probability of retaining any specified vertex subset. `standard_vertex_sampling` applies linearity to the one-, two- and four-vertex observations. `peel` finds and marks six distinct later partners. `PeelTrace.counts` proves the edge loss and crossing savings for every replay. `DrawingSemantics.marked` derives the strengthened line using the five-plane cap. `trim_crossing_edges` proves the deterministic deletion cost for an arbitrary threshold. `small_order_edges` handles orders zero, one and two.
* **Ordering and splitting.** `kept_order_inequality` charges a crossing at its later kept edge. `order_average_eq` proves the uniform permutation expectation by selecting the next edge without replacement. `priority_inequality` gives the summed rank bound. `priority_convex`, `priority_decreasing`, `sampled_convex` and `sampled_decreasing` establish the discrete shape conditions. `vertex_splitting` splits a shared Bernoulli vertex by induction over the foreign vertex set. `foreign_condition` computes the effect of conditioning on the centre edge. `degree_handshake` and `kept_counts` tie the proof to actual crossing pairs. `ordering_amplifier` derives the secant line.
* **Integrality.** `gain_on_lattice` proves the rational-lattice membership statement for any positive denominator making the slope integral. `lattice_secant` and `four_endpoint_loss` prove the two pointwise inequalities. `latticeLedger` constructs the eligible incidence counts from finite endpoint sets. `vertex_integrality` derives the new slope and intercept by exact expectation.
* **Discharging.** `euler_charge_identity` and `FivePlane.rail_euler` prove the face sum from the planar incidence identities. `rail_budget` covers the two-plane face cases. `packing_slack_identity` proves R2 equation (6) symbolically. `FivePlane.coarse_rows`, `refined_rows` and `weighted_rows` check all 46, 45 and 45 scalar budget inequalities, respectively. `coarse_dual` and `refined_dual` prove the variable-coefficient dual identities. `long_face_donation` and `quad_donation` charge each eligible side occurrence, including repeated neighbors.
* **Disk signatures.** `Disk.arc_table` computes the 24 admissible slot-pair types and `Disk.triple_counts` checks 104 triples per core. `Disk.finite_disk_signature` proves the port minima and the four short-support score implications. It checks all three-core choices and each possible omitted external edge. Equal omissions within a triple can share one representation. The implementation uses rectangular bit tables and proves that projecting any bit reads the corresponding concrete combination. Six packed column tables are independently checked against the slot and arc definitions. Four closed Cartesian-product certificates then use `decide +kernel`. `Disk.port_occurrences` relates the recorded port and multiplicity flags to the actual arc counts. Deduplicating all realized signatures into the Python verifier's set of 4,170 is unnecessary for these universal inequalities.
* **Constants.** `reciprocal_binomial` and `sampled_weight_closed` give the exact binomial identities. `bounded_power_sound` proves containment after every outward-rounded multiplication. `weight_bounds_sound` encloses the exact sampled weight. `ordering_rule` bounds both the finite difference and the two secant coefficients in their respective safe directions. `anchored_le_cubic` proves the optimization and `anchored_optimum` proves attainment. The numeric checks in the headline proofs use the same exact grid of 10⁻³⁶, including the case k = 45,060.

## Reproduction

The project is in [lean](lean/). Its [manifest](lean/lake-manifest.json) contains no external packages. The toolchain is Lean 4.34.0.

```sh
cd /Users/user/Developer/math/151-crossing-lemma-constant/lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Verify.lean
lake env leanchecker CrossingLemma
```

## Verification results

The final run used the stock Lake and Lean scheduler on arm64 macOS and the pinned Lean 4.34.0 toolchain, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. Timings are elapsed wall time on 4 December 2026.

| Command | Exit | Wall time |
|---|---:|---:|
| `lake clean` | 0 | 0.701 s |
| `lake build (immediately after cleaning)` | 0 | 183.958 s |
| `lake env lean Verify.lean` | 0 | 20.292 s |
| `lake env leanchecker CrossingLemma` | 0 | 93.283 s |
| `lake build (verified objects present)` | 0 | 0.628 s |

The clean build and verification produced zero warnings and zero errors. The independent checker exited silently with status 0. **The clean build exceeded the requested 60 seconds on this shared machine.** Two additional clean measurements during the performance check took 108.591 seconds with one Lean worker per source file and 116.207 seconds with a four-thread Lake runtime.

The audit printed the dependencies of 31 named results and inspected all 2,132 declarations owned by the project, including generated private declarations. The project imports no external Lean packages. All 44 library modules are reachable from the root import.

The following final scan covered the project directory, hidden files and generated text in the Lake cache. It returned exit status 1, the ripgrep status for zero matches.

```sh
rg --hidden --no-ignore -l 'sorry|admit|axiom |native_decide|unsafe|implemented_by' .
```

### Exact axiom audit output

```text
'CrossingLemma.cr_ge_inv_26_99_at_734' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_98_at_7369' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_96_at_757' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_584_at_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_432_at_78' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_4212_at_309' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_4199_at_463' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_41971_at_772' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_908_at_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_692_at_71' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.cr_ge_inv_26_575_at_194' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.prtt_conjecture_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.four_plane_deduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.simple_5_planar_160_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.simple_5_planar_440_63' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.weighted_5_plane_4613_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.Disk.finite_disk_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.bounded_power_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.six_marked_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.vertex_integrality' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.ordering_amplifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.convex_partner_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.sampled_weight_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.FivePlane.coarse_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.FivePlane.refined_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.DrawingSemantics.marked' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.sparse_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.gain_lattice_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.latticeLedger' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.Disk.port_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossingLemma.Hexagon.auxiliary_hexagon_insertion' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 2132 project declarations. No project-defined logical axioms.
```
