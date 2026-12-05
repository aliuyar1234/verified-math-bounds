# Track 161 Lean audit

**All four requested declarations pass the original [Verify.lean](lean/Verify.lean).** The universal results hold for every finite set of at least two distinct positive speeds. The sparse results hold for every such set satisfying the stated pair count. The library builds without warnings, and Lean's independent kernel replay passes. Each requested theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Statements

Let $V$ be a finite set of distinct positive natural numbers with $n=|V|\ge 2$. For a real radius $d$, write $U(d)$ for the subset of $[0,1]$ on which every $|vt-\operatorname{round}(vt)|>d$, and $g(d)$ for its Lebesgue measure. Lean proves that the rounded distance equals the infimum of the distances to all integers.

| Requested consequence | Scope proved in Lean |
| --- | --- |
| $g(1/(2n))>2^{-117}$ | Every allowed speed set |
| Some real $t$ has every distance greater than $(1+1/(2^{117}-1))/(2n)$ | Every allowed speed set |
| $g(1/(2n))>630289/10^7$ under the sparse hypothesis | Every sparse speed set, with the stronger lower bound $g_1>0.066830$ |
| Some real $t$ has every distance greater than $119018/(100000\cdot2n)$ under the sparse hypothesis | Every sparse speed set, with $g_{1.19018}>0.000633$ |

The exact sparse hypothesis counts pairs $(u,v)\in V^2$ with $u<v$ and $v/\gcd(u,v)\le64n$, and bounds 64 times their count by $n^2$.

## Mathematical evidence

- [Fourier.lean](lean/LonelyRunner/Fourier.lean) proves $2g(d)\ge 1-2nd+\sin(2\pi d)/\pi$ for every $0\le d<1/2$. [Bounds.lean](lean/LonelyRunner/Bounds.lean) gives the preliminary measure range $n<2^{116}$ and gap range $n<2^{117}$ and proves $g(1/(2n))\ge1/(\pi n)$ for every $n\ge2$.
- [Dilation.lean](lean/LonelyRunner/Dilation.lean) and [Periodization.lean](lean/LonelyRunner/Periodization.lean) prove $1-g(sd)\le s(1-g(d))$ for $s\ge1$ and $d\le1$. Consequently a proof of the unrestricted baseline measure bound would give the exact universal gap.
- [Centers.lean](lean/LonelyRunner/Centers.lean) proves both exact universal bounds at **any cardinality** if more than one speed in 256 has a slower partner with reduced height at most $2^{109}$. Under failure of the measure bound, at most $n/256$ speeds need deletion to ensure every surviving pair exceeds that height. The proof uses the common-center arc for each selected pair.
- [SparseCertificate.lean](lean/LonelyRunner/SparseCertificate.lean) bounds the two far-pair scalar expressions for every real argument in the specified range. A quadratic inequality on the second unit interval replaces the 8192-cell subdivision. With these bounds, the two expressions on the right of the sparse averaging inequality exceed $63030107/10^9$ and $2187/10^9$, respectively. The unrestricted sparse theorems below use independently certified finite mixtures.
- [Sieve.lean](lean/LonelyRunner/Sieve.lean) proves the mod-210 lower bound for every natural argument and proves $(6/5)L_c<1.074$ for the exact logarithmic coefficient. [PrimeFactorial.lean](lean/LonelyRunner/PrimeFactorial.lean) supplies the factorial remainder and prime-power expansion. [ChebyshevBound.lean](lean/LonelyRunner/ChebyshevBound.lean) deduces the bound $\psi(n)\le 1.074n+100\sqrt n$ and the estimate $\theta(x)\le1.2x$ above $2^{20}$.

## Sparse proof for arbitrary cardinality

1. [Multiplicity.lean](lean/LonelyRunner/Multiplicity.lean) splits the circle into the cells centered at the fastest speed's arc centers. Stretching a time around its cell center moves every slower runner by at most the increase in radius. This proves the integral dilation inequality for the excess above **every** multiplicity threshold. [TwoRadius.lean](lean/LonelyRunner/TwoRadius.lean) sums those inequalities to prove the two-radius bound for the unordered pair-overlap sum.
2. [Overlap.lean](lean/LonelyRunner/Overlap.lean) counts the integer residues contributing to the intersection of two arcs after dividing the speeds by their gcd. [Sawtooth.lean](lean/LonelyRunner/Sawtooth.lean) supplies the exact floor integral. Together they give $4d^2+[D((b+a)d)-D((b-a)d)]/(ab)$ for the full overlap of the two reduced speeds $a\le b$.
3. [SparseAveraging.lean](lean/LonelyRunner/SparseAveraging.lean) bounds the total contribution of close and far pairs for any certified finite mixture. The baseline uses 34 pairs of radii. The enlarged radius uses 39. A numerical optimization proposed the integer weights and radii. [SparseTables.lean](lean/LonelyRunner/SparseTables.lean) verifies them by kernel reduction. [SlopeKnots.lean](lean/LonelyRunner/SlopeKnots.lean) and [TableProof.lean](lean/LonelyRunner/TableProof.lean) prove that the finite checks bound the correction over every real argument. The optimizer contributes no premise to either theorem.
4. [Sparse.lean](lean/LonelyRunner/Sparse.lean) gives $g_1>0.066830$ and $g_{1.19018}>0.000633$, and deduces the two exact sparse declarations. These finite mixtures replace the continuous uniform and conditional Pareto laws of R3 Section 7.

## Universal proof for large, separated families

- [DenseTable.lean](lean/LonelyRunner/DenseTable.lean) checks the global slope cap for R3's 30-point mixture with dilations from $61/60$ to $90/60$. [DenseLayer.lean](lean/LonelyRunner/DenseLayer.lean) proves that a failure of the universal measure bound forces the integral of the surviving ordered-edge density to exceed **0.146684**. It also proves that any candidate upper envelope with integral at most 0.146684 fails at some positive threshold.
- [ValuationGraph.lean](lean/LonelyRunner/ValuationGraph.lean) constructs a maximizing vertex rectangle. Raising R3's quality to the eleventh power leaves integer exponents 40, 28 and 11. The proof gives the free restriction inequality and the additional prime-power factor for fixing a previously unfixed prime. [DenseGraph.lean](lean/LonelyRunner/DenseGraph.lean) applies this selection to the threshold graph, and [GraphProbabilities.lean](lean/LonelyRunner/GraphProbabilities.lean) converts the powered comparison into the relative cell probability bound.
- [Schur.lean](lean/LonelyRunner/Schur.lean) proves the weighted bipartite edge-count estimate and the exact positive weights for the two-by-two axis/interior matrix.

- [PrimeProducts.lean](lean/LonelyRunner/PrimeProducts.lean) verifies all 205 primes through 1270 and bounds the finite sieve Euler product by 2. [PrimeTail.lean](lean/LonelyRunner/PrimeTail.lean) proves R3's weighted prime-tail estimate above $2^{20}$.
- [PrimePacking.lean](lean/LonelyRunner/PrimePacking.lean) proves the $1.024$ interval prime-count coefficient specifically at exponents 53 and 87. The proof retains the negative lower endpoint in partial summation and checks nine dyadic ranges. This route uses the mod-210 Chebyshev bound in the previous paragraph.
- [SelbergNorm.lean](lean/LonelyRunner/SelbergNorm.lean) proves $\sum_d|w_d|<4z/G_z$ for the explicit weights. [SelbergDenominator.lean](lean/LonelyRunner/SelbergDenominator.lean) bounds $G_z$ below by the harmonic sum. [SelbergInversion.lean](lean/LonelyRunner/SelbergInversion.lean) and [SieveQuadratic.lean](lean/LonelyRunner/SieveQuadratic.lean) prove the optimal main coefficient and the quadratic sieve inequality. [RoughDensity.lean](lean/LonelyRunner/RoughDensity.lean) combines them with the prime-interval argument to prove the stated rough-number density for **all** sizes $X\ge 2^e$ at both exponents used in R3.

- [PrimeReference.lean](lean/LonelyRunner/PrimeReference.lean) supplies a reference level for each large unfixed prime in the maximizing graph. It proves the geometric-series seed, the four-cell inequality, the missing-mass iteration, and both edge-discard bounds. The five finite tables check 546 consecutive blocks from 1271 through $2^{20}$. The check tests an explicit divisor for each candidate excluded from its prime count. [PrimeBudgets.lean](lean/LonelyRunner/PrimeBudgets.lean) includes the infinite remainder and proves the two numerical costs on each of the five bands.
- [PackingDensity.lean](lean/LonelyRunner/PackingDensity.lean) proves both separated-fraction packing bounds using explicit divisor stripping. [WeightedPacking.lean](lean/LonelyRunner/WeightedPacking.lean) proves the logarithmic weighted bound by integrating the rectangle count along a hyperbola. [BoxWeight.lean](lean/LonelyRunner/BoxWeight.lean) proves the complementary square-root bound. [NeighborKernel.lean](lean/LonelyRunner/NeighborKernel.lean) combines them for an interior neighbor set.
- [SmoothRemainders.lean](lean/LonelyRunner/SmoothRemainders.lean) proves the signed and one-sided Euler bounds for finite sets of coprime small-prime remainders. [EulerConstants.lean](lean/LonelyRunner/EulerConstants.lean) bounds the associated sums numerically. [DenseContradiction.lean](lean/LonelyRunner/DenseContradiction.lean) proves the unit-deletion budget and final density contradiction conditional on the preliminary and final graph estimates.

- [PrimePartition.lean](lean/LonelyRunner/PrimePartition.lean) splits the actual speed factors into small, fixed, and active primes. It proves all three oriented edge budgets. [StarCoordinates.lean](lean/LonelyRunner/StarCoordinates.lean) transfers the original height separation to the rough fractions for actual neighbors. [ThresholdCoordinates.lean](lean/LonelyRunner/ThresholdCoordinates.lean) transfers circle budgets to both orientations of a threshold edge.
- [PackingRows.lean](lean/LonelyRunner/PackingRows.lean) lifts the natural-number packing theorems to arbitrary labeled neighbor sets with real cutoffs. [StarRows.lean](lean/LonelyRunner/StarRows.lean) proves the sharpened bound for an axis center and the possible contribution of one rough unit. [QualityBudget.lean](lean/LonelyRunner/QualityBudget.lean) proves the powered quality comparison for the selected rectangle and the resulting strict inequality needed by the graph argument.
- [EnvelopeReceipts.lean](lean/LonelyRunner/EnvelopeReceipts.lean) verifies 2,048 rational certificates for the weighted rectangle kernel, the two-by-two matrix bounds, and the density thresholds. [EnvelopeIntegral.lean](lean/LonelyRunner/EnvelopeIntegral.lean) proves that the integral of the resulting step function is below **0.146589**. The numerator sum is 4,943,761,247 at scale $10^{-7}$. The looser outward rounding retains a strict gap below 0.146684.

- [GoodEdges.lean](lean/LonelyRunner/GoodEdges.lean) proves the five-band discard estimate for the actual edges in the selected rectangle. [SelectedGraph.lean](lean/LonelyRunner/SelectedGraph.lean) selects both the rectangle and the reference levels at a threshold that exceeds the step function. [GoodGeometry.lean](lean/LonelyRunner/GoodGeometry.lean) constructs the oriented budgets for the surviving edges.
- [ClassGraph.lean](lean/LonelyRunner/ClassGraph.lean) derives separate edge counts for nonunit separated classes, unit-inclusive separated classes and distinct rough fractions. [RemovedUnits.lean](lean/LonelyRunner/RemovedUnits.lean) bounds the aggregate deletion by the sum of the two side sizes. [DyadicClasses.lean](lean/LonelyRunner/DyadicClasses.lean), [OverflowClasses.lean](lean/LonelyRunner/OverflowClasses.lean) and [DenominatorOverflow.lean](lean/LonelyRunner/DenominatorOverflow.lean) supply the remaining weighted class estimates. [CombinedGraph.lean](lean/LonelyRunner/CombinedGraph.lean) sums all six classes with their actual rational constants. [OperatorContradiction.lean](lean/LonelyRunner/OperatorContradiction.lean) turns the two resulting edge counts into the contradiction required by the quality argument.

[CellGeometry.lean](lean/LonelyRunner/CellGeometry.lean) applies the coordinate budgets and the powered numerical bounds at the selected threshold. [GraphExclusion.lean](lean/LonelyRunner/GraphExclusion.lean) proves that the selected rectangle cannot meet these bounds and its strict quality inequality at once. [Universal.lean](lean/LonelyRunner/Universal.lean) discharges the measure contradiction and obtains the gap by dilation. The outward-rounded comparison is $0.146589<0.146684$.

## Reproduction and complete output

Checks completed on 2026-12-05T01:22+01:00 using `leanprover/lean4:v4.34.0` from the `lean/` directory. The kernel replay covered all 117 project modules, including the library root. The acceptance file has SHA-256 `04a9349da8ac5e8875680a7b76342d5d18d4352b24c63cef269e2306fa8e1229`.

### Forbidden-token scan

```sh
python3 - <<'PY'
import os
from pathlib import Path

tokens = ('sorry', 'admit', 'axiom ', 'native_decide', 'implemented_by',
          'unsafe', 'opaque ', 'partial ', 'extern ', 'LC.Proof')
paths = []
for directory, folders, names in os.walk('..'):
    folders[:] = [folder for folder in folders if folder != '.lake']
    paths.extend(Path(directory) / n for n in names if n.endswith('.lean'))
hits = [(p, i, token) for p in sorted(paths)
        for i, line in enumerate(p.read_text().splitlines(), 1)
        for token in tokens if token in line]
print(f'Scanned {len(paths)} Lean source files outside .lake.')
print(f'Forbidden-token occurrences: {len(hits)}')
for hit in hits:
    print(*hit)
raise SystemExit(bool(hits))
PY
```

Exit code 0.

```text
Scanned 119 Lean source files outside .lake.
Forbidden-token occurrences: 0
```

### Library build

```sh
/Users/user/.elan/bin/lake build
```

Exit code 0.

```text
✔ [3210/3215] Built LonelyRunner.SlabBudgets (43s)
✔ [3211/3215] Built LonelyRunner.GraphExclusion (44s)
✔ [3212/3215] Built LonelyRunner.ChosenCell (65s)
✔ [3213/3215] Built LonelyRunner.Universal (100s)
✔ [3214/3215] Built LonelyRunner (91s)
Build completed successfully (3215 jobs).
```

### Unchanged acceptance file

```sh
/Users/user/.elan/bin/lake env lean Verify.lean
```

Exit code 0.

```text
'LonelyRunner.lonely_runner_universal_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_uncovered_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_sparse_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_sparse_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Auxiliary theorem audit

```sh
/Users/user/.elan/bin/lake env lean VerifyProved.lean
```

Exit code 0.

```text
'LonelyRunner.distZ_eq_iInf' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.fourier_uncovered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.baseline_fourier_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.uncovered_measure_below_two_pow_116' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.universal_gap_below_two_pow_117' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sparse_measure_card_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sparse_gap_card_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.uniform_far_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.pareto_far_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.uniform_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.pareto_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.chebyshevStep_lower' depends on axioms: [propext, Quot.sound]
'LonelyRunner.covered_dilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.gap_of_uncovered_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.chebyshevSlope_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.removed_centers_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.r3_deletion_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.r3_bounds_of_many_close_predecessors' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.excessMass_dilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.two_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.pair_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sparse_baseline_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sparse_enlarged_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_sparse_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_sparse_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dense_layer_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dense_threshold_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.valuation_graph_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dense_maximal_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.valuation_probability_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.rectangle_probability_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.schur_edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.schur_two_type_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.universal_bounds_of_layer_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.factorial_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.factorial_vonMangoldt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.psi_mod210' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.theta_tail_mod210' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.smallPrimeTable_length' does not depend on any axioms
'LonelyRunner.mem_smallPrimeTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sieve_euler_product_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.large_prime_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.rough_density_prime_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sum_totient_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sieveWeight_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.harmonic_le_sieveDenom' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.sieveWeight_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.divisor_quadratic_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.rough_sieve_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.rough_density_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.prime_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.prime_band_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.good_edges_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.valuationGain_fixed_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.oriented_edge_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.reconstruct_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.full_height_le_parts' depends on axioms: [propext, Quot.sound]
'LonelyRunner.separated_axis_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.separated_interior_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.hyperbola_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.separated_two_axis_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.separated_interior_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.signed_smooth_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.one_sided_smooth_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.signed_euler_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.one_sided_euler_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.density_switch_primary' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.unit_deletion_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.final_density_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dense_deviation_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dense_product_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.threshold_edge_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.graph_quality_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.quality_to_operator' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.gridEnvelope_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.envelope_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.certifiedEnvelope_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.selected_reference_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.cell_operator_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.continuous_slab_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.chosen_cell_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.incident_edge_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.separated_class_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.inclusive_class_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.distinct_class_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.removed_unit_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.dyadic_groups_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.numerator_overflow_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.denominator_overflow_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.combined_graph_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.operator_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.exclude_selected_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_uncovered_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.lonely_runner_universal_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent kernel replay

```sh
/Users/user/.elan/bin/lake env leanchecker -v LonelyRunner
```

Exit code 0.

```text
replaying LonelyRunner
replaying LonelyRunner.DenominatorOverflow
replaying LonelyRunner.Fourier
replaying LonelyRunner.TypedStar
replaying LonelyRunner.GridIntegral
replaying LonelyRunner.Bounds
replaying LonelyRunner.DyadicClasses
replaying LonelyRunner.Overlap
replaying LonelyRunner.GraphExclusion
replaying LonelyRunner.EnvelopeIntegral
replaying LonelyRunner.DeviationRange
replaying LonelyRunner.Sparse
replaying LonelyRunner.AxisRows
replaying LonelyRunner.PrimeData2
replaying LonelyRunner.SlopeKnots
replaying LonelyRunner.SlabChecks
replaying LonelyRunner.PrimeIteration
replaying LonelyRunner.RemovedUnits
replaying LonelyRunner.StarSeparation
replaying LonelyRunner.PrimeTail
replaying LonelyRunner.KnotTable
replaying LonelyRunner.ChosenCell
replaying LonelyRunner.ChebyshevBound
replaying LonelyRunner.StarCoordinates
replaying LonelyRunner.PackingConstants
replaying LonelyRunner.DyadicTail
replaying LonelyRunner.PrimeData4
replaying LonelyRunner.TwoRadius
replaying LonelyRunner.StarRows
replaying LonelyRunner.SlabArithmetic
replaying LonelyRunner.EdgeSeparation
replaying LonelyRunner.Sieve
replaying LonelyRunner.DenseContradiction
replaying LonelyRunner.PrimeData3
replaying LonelyRunner.NeighborKernel
replaying LonelyRunner.EulerStopping
replaying LonelyRunner.BoxWeight
replaying LonelyRunner.PrimePartition
replaying LonelyRunner.SparsePairs
replaying LonelyRunner.PrimePacking
replaying LonelyRunner.SlabTable
replaying LonelyRunner.Periodization
replaying LonelyRunner.RoughDensity
replaying LonelyRunner.TableProof
replaying LonelyRunner.SelbergNorm
replaying LonelyRunner.PrimeData1
replaying LonelyRunner.GeometricKernel
replaying LonelyRunner.EnvelopeNorm
replaying LonelyRunner.CombinedGraph
replaying LonelyRunner.ConcentrationScalar
replaying LonelyRunner.EnvelopeData
replaying LonelyRunner.PrimeData5
replaying LonelyRunner.OverflowClasses
replaying LonelyRunner.RatioFactors
replaying LonelyRunner.ClassGraph
replaying LonelyRunner.PackingDensity
replaying LonelyRunner.DeviationEval
replaying LonelyRunner.SelectedGraph
replaying LonelyRunner.DenseTable
replaying LonelyRunner.GraphProbabilities
replaying LonelyRunner.ValuationConcentration
replaying LonelyRunner.Sawtooth
replaying LonelyRunner.DenseGraph
replaying LonelyRunner.EnvelopeReceipts
replaying LonelyRunner.PrimeBand
replaying LonelyRunner.SelbergWeights
replaying LonelyRunner.UniversalReduction
replaying LonelyRunner.Universal
replaying LonelyRunner.SlabGrid
replaying LonelyRunner.SelbergInversion
replaying LonelyRunner.GoodEdges
replaying LonelyRunner.PrimeRemainder
replaying LonelyRunner.DenseGeometry
replaying LonelyRunner.LogPacking
replaying LonelyRunner.FractionPacking
replaying LonelyRunner.QualityBudget
replaying LonelyRunner.DensitySwitch
replaying LonelyRunner.SparseTables
replaying LonelyRunner.SparseAveraging
replaying LonelyRunner.DivisorStripping
replaying LonelyRunner.GoodGeometry
replaying LonelyRunner.EulerConstants
replaying LonelyRunner.EulerCoordinates
replaying LonelyRunner.PrimeBlockCount
replaying LonelyRunner.DiscreteAveraging
replaying LonelyRunner.CellGeometry
replaying LonelyRunner.Schur
replaying LonelyRunner.SlabLogic
replaying LonelyRunner.DistinctRow
replaying LonelyRunner.MatrixWeights
replaying LonelyRunner.RatioGraph
replaying LonelyRunner.Dilation
replaying LonelyRunner.ValuationGraph
replaying LonelyRunner.StarStopping
replaying LonelyRunner.ClassCosts
replaying LonelyRunner.ThresholdCoordinates
replaying LonelyRunner.SparseCertificate
replaying LonelyRunner.ValuationLaw
replaying LonelyRunner.PrimeTailCosts
replaying LonelyRunner.SelbergDenominator
replaying LonelyRunner.SieveQuadratic
replaying LonelyRunner.SlabBudgets
replaying LonelyRunner.PrimeBudgets
replaying LonelyRunner.EnvelopeOperator
replaying LonelyRunner.Multiplicity
replaying LonelyRunner.SmoothRemainders
replaying LonelyRunner.DenseLayer
replaying LonelyRunner.PrimeFactorial
replaying LonelyRunner.PrimeBlocks
replaying LonelyRunner.OperatorContradiction
replaying LonelyRunner.PrimeReference
replaying LonelyRunner.PrimeProducts
replaying LonelyRunner.PackingRows
replaying LonelyRunner.Centers
replaying LonelyRunner.Circle
replaying LonelyRunner.SlabSound
replaying LonelyRunner.WeightedPacking
```
