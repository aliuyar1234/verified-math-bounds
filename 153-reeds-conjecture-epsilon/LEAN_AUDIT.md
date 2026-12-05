# Track 153 Round 2 Lean audit

**The universal graph-colouring theorems remain open in this formalization.** Lean proves the finite matching results, exact interpolation inequalities and numerical flag certificates described below. It proves the large-clique branch of Theorem A from the stated published input. The verified numerical conclusions apply to distributions satisfying the encoded rows. A proof that every required graph neighbourhood supplies such a distribution and the required offer probabilities is still missing.

## Results and their scope

| Report lines | Kernel-checked result | Lean source |
|---|---|---|
| 48–52 | Greedy matching processes an arbitrary finite enumeration in decreasing weight order. Its output partitions the input. The number of final parts touching any chronological prefix is at most (j+W)/2. H1 holds with the actual largest weight, over any linearly ordered field. | `Pairing.H1` in `Weighted.lean`, `Trace.partition` and `prefixFinal` in `Prefix.lean` |
| 165–185 | The finite Hall theorem, the exact three list-size hypotheses for a complete graph minus a matching, residual lists obtained from vertex-criticality, and the clipped edge-count induction (2). | `Hall.lean`, `Matching.lean`, `Residual.lean`, `Critical.lean`, `FiniteGraph.lean` |
| 56–78, 187–197 | Equation (3) from (2) and the unmatched-vertex bound. Reciprocal chord algebra, equation (4), and H4 assuming H3. | `Structural.lean`, `Analysis.lean` |
| 94–111 | Weighted Cauchy inequality and quadratic stopping-credit maximization. | `Structural.lean` |
| 115–132, 245–277 | Pointwise seventh Bonferroni inequality for every natural count. All 24 Hermite remainder factorizations and signs hold throughout their domains. The bivariate integrated triple majorant follows from an exact cubic quadrature identity and a fourth-power error formula. | `Analysis.lean`, `Hermite.lean`, `Integrated.lean` |
| 12–18, 134, 305 | Continuous endpoint 103/280, monotonicity on the full interval, triangle-density endpoint substitution given the stated overlap and triangle estimates, and the derivative bounds in the report. The square-root parameter is represented by its nonnegative root. | `Analysis.lean`, `Curve.lean`, `Charge.lean` |
| 136–153 | The 156 computed orbit sets partition all 32,768 labelled graph masks. For each mask the membership count is one. All 1,928 decoded rows are checked against the graph-side vector evaluator. Each of the 4,506 multiplier appearances is linked to its specific checked row. | `Partition.lean`, `OrbitMembership.lean`, `GraphRows.lean`, `Matrix.lean`, `Source00.lean`–`Source30.lean`, `Provenance.lean` |
| 142–153 | All 31 witnesses have nonnegative integer multipliers and offer weights totalling exactly 10¹⁰. Every scalar orbit score exceeds (41/250)·hi + 10⁻⁶. The closed cover applies to parameters in any linear order containing the rational endpoints, including irrational parameters in the real interval. | `OrbitBounds.lean`, `OrderCover.lean` |
| 146, 330–337 | For 0 < α ≤ 3/5 the matching savings exceed (41/250+1/1000)α. The endpoint density is 94752/390625. Bounding its square root by 1/2 gives a slope of at least 2632/15625. Both fixed schedule inequalities hold exactly. | `Analysis.lean` |
| 142–153 | Both sparse minima have a lower bound for every orbit and an attaining orbit. They are exactly 22767117397/175000000000 and 2181080783653/10¹³. The two sparse witnesses use compatible threshold, square and offer keys. | `OrbitBounds.lean`, `Provenance.lean` |
| 138–146 | Expanding the checked integer dot product gives the rational weighted row sum. Weak duality converts feasible orbit distributions into savings bounds. | `Expectation.lean`, `FiniteBounds.lean` |
| 146, 167, 308–337 | The large-clique branch follows from Reed's named input. The sparse reduction states the additional graph-specific premises needed to use Appendix C. | `Transfer.lean`, `Reductions.lean` |

Lean source paths in this audit are relative to [lean/ReedConjecture](lean/ReedConjecture). The report line numbers refer to the [supplied Round 2 report](R2_REPORT.md).

## What the numerical check means

The kernel constructs the 15 edge-indicator tables for the 720 permutations of the labels of each representative. Each graph gets 720 equally weighted labellings, including stabilizer multiplicity. The reference Python program averages over distinct labellings. Both conventions give the usual uniform relabelling average. Rooted square matrices cover the Cartesian product of both canonical flag alphabets in each of the 12 used root types. The source checker recomputes graph features, offer terms and row specifications. The interval checker recomputes costs, checks every division used for integer scaling, and checks margins. The scalar projection theorem proves that cross-digit carries cannot manufacture an interval victory. The generic minima also require an orbit of equality. [MatrixCoverage.lean](lean/ReedConjecture/MatrixCoverage.lean) · [Lanes.lean](lean/ReedConjecture/Lanes.lean) · [Scalar.lean](lean/ReedConjecture/Scalar.lean)

The evaluator defines the two Round 1 offers and eight Hermite offers, g1 through g10. The supplied multipliers use g1, g2, g3 and g5. Degree-selector partition rows support both j and u, although no du key occurs in this dataset. The generator translates the supplied compressed certificate into concrete Lean terms. The kernel checks those terms. The SHA-256 values below identify the source snapshots. There is a direct single-labelled-mask evaluator in `Flags.entry` and an independently written bit-parallel evaluator in `Bitmap.compileRow`. The latter is the evaluator used in the 1,928 proofs. A general Lean theorem equating every projection of its bit-count, shuffle, and rooted-feature arithmetic with the direct six-sample definition is outstanding. Equality of packed row values and the scalar soundness of the subsequent interval arithmetic are separate results in this project. [Flags.lean](lean/ReedConjecture/Flags.lean) · [Bitmap.lean](lean/ReedConjecture/Bitmap.lean) · [GraphRows.lean](lean/ReedConjecture/GraphRows.lean)

## Boundary of the colouring claims

`Reed.Transfer.AnalyticTransferAssumptions` has exactly five fields. Each is a typed proposition. [Transfer.lean](lean/ReedConjecture/Transfer.lean#L85)

| Field | Explicit mathematical input |
|---|---|
| `reedLargeClique` | At sufficiently large maximum degree, the midpoint colouring bound in the range 10⁹(D+1−ω) < D+1. This is the specialization invoked at report line 146. |
| `noelWestWuZhu` | A k-colourable n-vertex graph is list-colourable from lists of size max(k, ⌈(n+k−1)/3⌉). |
| `kiersteadSalmonWang` | A complete multipartite graph with k nonempty parts of size four is list-colourable from lists of size ⌊3k/2⌋. Only the upper bound is assumed. |
| `paletteSplit` | For fixed bin probabilities and a fixed positive error, sufficiently large palettes admit a common assignment meeting the stated simultaneous lower quotas for at most D lists of size at most 2D. |
| `appendixC` | For a regular graph, given a finite family of valid local no-offer polynomials and a uniform initial neighbourhood saving b, a sufficiently large graph is colourable with at most ⌊(1−b+η)D⌋ colours. The hypotheses define no-offer probability using explicit priority permutations and define neighbourhood means using injective six-samples. |

The proved large-clique corollary invokes `reedLargeClique`. The sparse reduction invokes `appendixC`. The other three fields have no downstream use in a proved colouring corollary yet. The concrete finite-distribution corollaries use rational masses. The abstract weak-duality theorem works over a linearly ordered field. The sparse target uses rational positive error tolerances.

The outstanding graph arguments include the random-list application of H1, the peeling limit leading to H3, the clique-packing and partition arguments yielding the full hereditary and partition rows, the expectation identities for the degree selectors and squares under sampling, and the local probabilistic derivation of the offer bounds in Appendix B. For the sparse reductions one must also handle regularization and prove the required initial neighbourhood lower bounds with uniform vanishing error. These are additional obligations beyond the five fields. `Transfer.TheoremA` and `Transfer.TheoremB` are proposition definitions. Neither global conclusion has been derived from the five fields alone. Publication priority is outside the kernel result.

The original Python verifier exercises the Round 1 primal-basis diagnostics and example stress tests. Those diagnostics and the report’s comparisons with other methods are outside the Lean theorem inventory.

## Reproduction

Run these commands from [the Lean project](lean). The toolchain is pinned to Lean 4.34.0. The Lake manifest has no external package dependencies.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
~/.elan/bin/lake env leanchecker ReedConjecture
```

All generated Lean data needed to build are included. To reproduce them from the supplied inputs, run `python3 -B generate_tables.py`, `python3 -B generate_flags.py`, `python3 -B generate_hermite.py`, `python3 -B generate_curve.py`, and `python3 -B generate_source_checks.py` from the same directory. An independent regeneration into a temporary directory reproduced all 52 generated Lean modules byte for byte. The kernel does not execute Python.

The two finite schedule costs are exactly 2247483647/107374181326258176 and 2351799813685247/112589990684261274100093157376, below 10⁻⁶ and 10⁻¹² respectively.

The first benchmark used the interval [3/5, 4/5] and all 156 orbit entries. It passed before expansion to the 31-interval cover. On the compact integer encoding, that benchmark took 7.94 s to build and 3.56 s to replay `ReedConjecture.Witnesses`. Its purpose was to measure the interval arithmetic. The full graph reconstruction adds work beyond that benchmark.

The original `python3 -B verify_r2.py` also exited 0 and printed `PASS`. It reported the least Reed margin as 4341904463075323968779/949314240000000000000000000 on [57/64, 143/160]. The Lean interval theorem proves the requested strict 10⁻⁶ margin on every interval. It does not assert that particular fraction is globally minimal.

| Source | SHA-256 |
|---|---|
| `R2_REPORT.md` | `bb2b445907ce18f6a27bf5156db5665e172b922674d582622d1cdfafd18a433e` |
| `verify_r1.py` | `30b8aabd88240b79eaa10a025ef1f9f1cd36d69d03cbb508b5a0bfd74726e6b0` |
| `verify_r2.py` | `0f8e2cfbd44763a90b01ccb756f49b56e45f3d9eab95303983610e261f289fe1` |

## Theorem index

The number after each name is its Lean source line. Internal proof lemmas are included. Generated families are indexed by their exact naming and line rules below.

| Lean file | Report lines | Theorems and Lean lines |
|---|---|---|
| [Analysis.lean](lean/ReedConjecture/Analysis.lean) | 56–78, 115–119, 134, 146, 187–197, 330–337 | `legendreMatching` 8, `legendreHarmonic` 20, `lowAlpha` 34, `lowAlphaEndpoint` 50, `overlapRange` 60, `derivativeRatio` 67, `derivativeBounds` 73, `continuousEndpoint` 79, `derivativeMargin` 80, `hardSchedule` 83, `middleSchedule` 84, `seventhBonferroni` 96 |
| [Charge.lean](lean/ReedConjecture/Charge.lean) | 134, 305 | `phi_law` 8, `charge_monotone` 11, `charge_lipschitz` 26, `triangle_substitution` 44 |
| [Cover.lean](lean/ReedConjecture/Cover.lean) | 142–153 | `chain_covered` 12, `closedCover` 31, `allMargins` 33, `finiteReedCover` 69, `sparse_seven_twentyfifths` 74, `sparse_half` 79 |
| [Critical.lean](lean/ReedConjecture/Critical.lean) | 165–185 | `degree_perm` 18, `edges_perm` 21, `delete_one` 33, `delete_two` 38, `pair_first` 61, `match_bound` 66 |
| [Curve.lean](lean/ReedConjecture/Curve.lean) | 12–18, 134, 305 | `difference_identity` 11, `plus_nonneg` 16, `smooth_numerator` 18, `monotone_smooth` 26, `endpoint` 47, `monotone_continuous` 51 |
| [Duality.lean](lean/ReedConjecture/Duality.lean) | 138–146 | `avg_add` 11, `avg_mul` 17, `avg_nonneg` 23, `avg_congr` 33, `avg_mono` 39, `exchange` 49, `mixture_bound` 63 |
| [Expectation.lean](lean/ReedConjecture/Expectation.lean) | 138–153 | `regroup` 15, `castNumerator` 32, `orbitSaving_expansion` 44, `expected_bound` 59 |
| [FiniteBounds.lean](lean/ReedConjecture/FiniteBounds.lean) | 138–153 | `reed_distribution` 10, `sparse28_distribution` 22, `sparse50_distribution` 28 |
| [FiniteGraph.lean](lean/ReedConjecture/FiniteGraph.lean) | 165–185 | `critical_matching_edges` 6 |
| [GramCache.lean](lean/ReedConjecture/GramCache.lean) | 136–142 | `gramTable_valid` 29, `cachedGram_correct` 45 |
| [Hall.lean](lean/ReedConjecture/Hall.lean) | 183 | `card_cons` 10, `card_congr` 14, `card_mono` 21, `card_zero` 31, `card_single` 37, `card_difference` 46, `card_union` 52, `combine` 69, `marriage` 92 |
| [Hermite.lean](lean/ReedConjecture/Hermite.lean) | 125–132 | `identities` 48, `positiveCoefficients` 55, `remainderSigns` 60 |
| [Integrated.lean](lean/ReedConjecture/Integrated.lean) | 125–132, 257–264 | `cubic_quadrature` 10, `integrated_majorant` 17, `reciprocal_offers` 50 |
| [Lanes.lean](lean/ReedConjecture/Lanes.lean) | 142–153 | `digit_shift` 6, `digit_and` 9, `radix_pos` 12, `ones_properties` 14, `mask_digit` 18, `column_bound` 34, `up_rec` 46, `integer_eq` 63, `stage_rec` 66, `linear_bound` 84, `int_digit` 102 |
| [Matching.lean](lean/ReedConjecture/Matching.lean) | 178–185 | `mem_vertices` 11, `length_vertices` 15, `card_append` 38, `card_le_length` 41, `count_partial` 44, `restrict_size` 55, `disjointHall` 71, `listColouring` 122 |
| [MatrixCoverage.lean](lean/ReedConjecture/MatrixCoverage.lean) | 136–142 | `flagMatrixShape` 7, `reconstruct` 11, `completeGram` 23 |
| [OrbitBounds.lean](lean/ReedConjecture/OrbitBounds.lean) | 142–153 | `sizes_720` 13, `normalized` 16, `attained` 53, `reed_interval_orbits` 84, `generic_exact` 95, `sparse28_orbits` 99, `sparse50_orbits` 106 |
| [OrbitMembership.lean](lean/ReedConjecture/OrbitMembership.lean) | 136–142 | `priorOK` 7, `counting` 16, `exactly_one` 32 |
| [OrderCover.lean](lean/ReedConjecture/OrderCover.lean) | 144–153 | `full_order_cover` 6 |
| [Pairing.lean](lean/ReedConjecture/Pairing.lean) | 48–52 | `greedy_trace` 30, `Trace.subset` 43, `Trace.independent` 51, `Trace.counts` 63, `prefixCount` 73, `eraseMass` 88, `headMass` 101, `olderHeavier` 112, `massCongr` 126, `abel` 135, `weightedPairing` 181 |
| [Partition.lean](lean/ReedConjecture/Partition.lean) | 136–142 | `orbit_partition` 6 |
| [Prefix.lean](lean/ReedConjecture/Prefix.lean) | 48–52 | `Trace.edges` 5, `Trace.partition` 21, `touched_later` 38, `prefixFinal` 55 |
| [Reductions.lean](lean/ReedConjecture/Reductions.lean) | 146, 167, 308–337 | `colourable_mono` 7, `subset_sublist` 11, `max_member` 21, `max_upper` 34, `clique_le_delta` 40, `theoremA_largeClique` 60, `pullback` 73, `sparse_reduction` 81 |
| [Residual.lean](lean/ReedConjecture/Residual.lean) | 165–185 | `image_card_le` 10, `cardinal_restrict` 34, `critical_residual` 69 |
| [Scalar.lean](lean/ReedConjecture/Scalar.lean) | 142–153 | `sumLoop` 11, `magnitudeLoop` 17, `packed_at_zero` 26, `accepted_of_check` 38, `Accepted.bounds` 82, `Accepted.scalar` 92 |
| [Stopping.lean](lean/ReedConjecture/Stopping.lean) | 178–185 | `target_drop` 23, `induction` 44 |
| [Structural.lean](lean/ReedConjecture/Structural.lean) | 56–78, 94–111, 187–197 | `density_from_matching` 7, `harmonic_chord` 26, `harmonic_degree` 32, `weighted_cauchy` 42, `credit_optimum` 50, `matching_interval_cost` 69 |
| [Weighted.lean](lean/ReedConjecture/Weighted.lean) | 48–52 | `maxBounds` 12, `permMass` 24, `H1` 33 |

The following generated families correspond to report lines 136–153.

- **Row checks.** For 0 ≤ i < 1,928, `row{i}_agrees` occurs in `Source{floor(i/64):02}.lean` at line 7 + 2(i mod 64). The preceding line gives the literal row key. The 1,928 corresponding table declarations are in `Tables.lean`.
- **Witness checks.** For 0 ≤ j < 33, `witness{j}_verified` occurs in `Witnesses.lean` at line 6 + 2j. Its preceding declaration specifies the ordered rows, weights, endpoints and common denominator. Indices 31 and 32 are the two sparse witnesses.
- **Edge planes.** `EdgePlanes.lean` proves the literal plane equal to the permutation construction for each of the 15 edges. `edge0_valid` 6, `edge1_valid` 8, `edge2_valid` 10, `edge3_valid` 12, `edge4_valid` 14, `edge5_valid` 16, `edge6_valid` 18, `edge7_valid` 20, `edge8_valid` 22, `edge9_valid` 24, `edge10_valid` 26, `edge11_valid` 28, `edge12_valid` 30, `edge13_valid` 32, `edge14_valid` 34.
- **Rooted square counts.** Each `Gram{t}_{r}.lean` proves its entire table agrees with the graph evaluator. `gramTable0_0_valid` 23, `gramTable2_0_valid` 407, `gramTable2_1_valid` 407, `gramTable4_1_valid` 263, `gramTable4_12_valid` 263, `gramTable4_13_valid` 263, `gramTable4_15_valid` 263, `gramTable4_3_valid` 263, `gramTable4_30_valid` 263, `gramTable4_31_valid` 263, `gramTable4_63_valid` 263, `gramTable4_7_valid` 263.
- **Provenance.** Each checked witness is attached to the exact rows used by the arithmetic verifier in `Provenance.lean`. `attachment0` 1944, `attachment1` 1946, `attachment2` 1948, `attachment3` 1950, `attachment4` 1952, `attachment5` 1954, `attachment6` 1956, `attachment7` 1958, `attachment8` 1960, `attachment9` 1962, `attachment10` 1964, `attachment11` 1966, `attachment12` 1968, `attachment13` 1970, `attachment14` 1972, `attachment15` 1974, `attachment16` 1976, `attachment17` 1978, `attachment18` 1980, `attachment19` 1982, `attachment20` 1984, `attachment21` 1986, `attachment22` 1988, `attachment23` 1990, `attachment24` 1992, `attachment25` 1994, `attachment26` 1996, `attachment27` 1998, `attachment28` 2000, `attachment29` 2002, `attachment30` 2004, `attachment31` 2006, `compatible31` 2007, `attachment32` 2009, `compatible32` 2010.

Total theorem declarations in the project sources: **2,166**.

## Verification on the delivered tree

The pinned compiler reported Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, arm64 macOS. The three commands ran after `lake clean`, with `LEAN_NUM_THREADS=5`.

| Command | Exit | Wall time | Observed output |
|---|---:|---:|---|
| `lake build` | 0 | 521.39 s | `Build completed successfully (86 jobs).` No warnings. |
| `lake env lean Verify.lean` | 0 | 10.02 s | 37 axiom reports, reproduced verbatim below. |
| `lake env leanchecker ReedConjecture` | 0 | 372.10 s | Empty stdout and stderr, 0 bytes combined. |

The full cold run and replay took 903.51 seconds. This exceeds the suggested two-minute target. The build contained 84 project oleans under the checked module prefix. A scan of the 85 delivered Lean source files found zero occurrences of the prohibited declarations, placeholders and evaluation escapes listed in the request.

## Exact axiom output

All 37 axiom reports in [Verify.lean](lean/Verify.lean) fall within the specified allowlist.

<details>
<summary>Verbatim Lean output</summary>

```text
'Reed.Pairing.H1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Pairing.prefixFinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Pairing.Trace.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Matching.listColouring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Critical.critical_matching_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Structural.density_from_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.legendreMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.legendreHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Structural.harmonic_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Structural.credit_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Hermite.identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Hermite.remainderSigns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Hermite.reciprocal_offers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Hermite.integrated_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.seventhBonferroni' depends on axioms: [propext, Quot.sound]
'Reed.Curve.triangle_substitution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Curve.monotone_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Curve.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.lowAlpha' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.lowAlphaEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.hardSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.middleSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Six.orbit_partition' depends on axioms: [propext]
'Reed.Six.exactly_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Bitmap.cachedGram_correct' depends on axioms: [propext, Quot.sound]
'Reed.Bitmap.completeGram' depends on axioms: [propext, Quot.sound]
'Reed.Provenance.compatible31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Provenance.compatible32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.orbitSaving_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.full_order_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.sparse28_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.sparse50_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.reed_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.sparse28_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.sparse50_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Transfer.theoremA_largeClique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reed.Transfer.sparse_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
