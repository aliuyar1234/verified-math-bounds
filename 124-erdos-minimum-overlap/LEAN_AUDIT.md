# Track 124 Lean audit

The Lean kernel verified **`MinimumOverlap.continuous_lower_bound`** and **`MinimumOverlap.discrete_lower_bound`** on December 5, 2026. Both give the exact constant **380635951724713 / 10¹⁵**. The first theorem uses the complement supported on [0,2]. The second holds for every positive integer size. Its proof applies the exact step-function transfer. [Theorems](lean/MinimumOverlap/Record.lean) · [Signature and dependency checks](lean/Verify.lean) · [Discrete transfer](lean/MinimumOverlap/Lift.lean)

## Exact statements

Both declarations are in namespace `MinimumOverlap`, with the measure theory notation open.

```lean
theorem continuous_lower_bound
    (f : ℝ → ℝ) (hf : Measurable f) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 2)
    (hrange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmass : (∫ x, f x) = 1)
    (M : ℝ) (hM : ∀ t : ℝ, (∫ x, f x * (Set.Icc (0 : ℝ) 2).indicator (fun y => 1 - f y) (x + t)) ≤ M) :
    (380635951724713 : ℝ) / 10^15 ≤ M

theorem discrete_lower_bound
    {n : ℕ} (hn : 0 < n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * n)) (hcard : A.card = n) :
    ∃ k : ℤ, ((380635951724713 : ℝ) / 10^15) * n ≤
      ((A.filter (fun (a : ℕ) =>
        (a : ℤ) + k ∈ (Finset.Icc 1 (2 * n) \ A).image (fun b : ℕ => (b : ℤ)))).card : ℝ)
```

## From a measurable function to the certificate

* Randomly shifting the grid expresses each signed mixture of overlaps as an integral of cell products. The moving first moment has the claimed mean, and the symmetrized spin energy determines the zero-lag overlap. The sharp variance bound also gives the Bessel estimate used by the source. [Grid identity](lean/MinimumOverlap/WeightedGrid.lean) · [First moment](lean/MinimumOverlap/Moment.lean) · [Sharp variance](lean/MinimumOverlap/PhysicalVariance.lean) · [Bessel estimate](lean/MinimumOverlap/Deficit.lean)
* The dual polynomial includes the signed lag mixture, diagonal slacks, wrapped energy, first moment, and phase offset. The positive product and odd-clique cuts hold for fractional cell colours. Integration gives the physical source inequality for every admissible function. [Polynomial model](lean/MinimumOverlap/LeafModel.lean) · [Cut validity](lean/MinimumOverlap/SourceCuts.lean) · [Integrated inequality](lean/MinimumOverlap/LeafExpectation.lean)
* All 19 complete symmetric matrices have positive-semidefinite proofs. Their dimensions in source order are 503, 363, 503, 403, 143, 103, 83, 63, followed by eleven matrices of dimension 43. The first matrix retains the specified spin diagonal payment. The declarations are `MinimumOverlap.Certificate.Leaf0.positive_semidefinite` through `MinimumOverlap.Certificate.Leaf17.positive_semidefinite`, and `MinimumOverlap.Certificate.OuterMatrix.positive_semidefinite`. The kernel checks the source polynomial against the Gram matrix at every coordinate. Signed integer packing and support masks keep the large row checks finite. [Gram certificate](lean/MinimumOverlap/GramRows.lean) · [Large polynomial identity](lean/MinimumOverlap/LargeResidual.lean) · [Final 43-coordinate matrix](lean/MinimumOverlap/OuterMatrix.lean)
* Four of the matrices carry 54,308 positive-product and odd-clique cut instances. Lean checks the constant coordinate, the phase coordinate and both endpoint spins in 73 blocks, then proves that combining the blocks reproduces the full source polynomial. It checks every remaining row directly. The constant-coordinate lag sums use verified segments in each orientation. [Cut aggregation](lean/MinimumOverlap/CutTotals.lean) · [Grid segments](lean/MinimumOverlap/GridSegments.lean) · [First full residual](lean/MinimumOverlap/Residuals/Leaf0.lean)
* The central leaf uses all 70 strips. The small-lag estimate, refinement identity, coefficient updates and branch prices act on the measured overlap. The central comparison contradicts the integrated source inequality under the cap. Leaf 1 already reaches the target with the six paid lag pairs and the zero lower bound for its additional variance gain. The other outer leaves use their matrix endpoint inequalities. [Physical central comparison](lean/MinimumOverlap/Central.lean) · [Central contradiction](lean/MinimumOverlap/BindingClosure.lean) · [Six-lag certificate](lean/MinimumOverlap/TunedClosure.lean) · [Source interval cover](lean/MinimumOverlap/SourceCover.lean)
* Exchanging the colours covers negative first moments. The continuous bound then transfers without rounding loss to integer shifts of a finite partition. [Colour exchange](lean/MinimumOverlap/Normalization.lean) · [Final assembly](lean/MinimumOverlap/Record.lean)

## Verification

The project uses Lean 4.34.0 and Mathlib v4.34.0. The canonical run below used four Lean workers and the local dependency cache. Wall times were measured with a monotonic clock. The build was incremental. The checker reported 760 replayed modules, one for each Lean source file in the project. The exact dependency set of each headline declaration was `[propext, Classical.choice, Quot.sound]`.

| Command in `lean/` | Exit | Wall time (s) |
| --- | ---: | ---: |
| Forbidden-source scan | 1 | 0.037108 |
| `lake build` | 0 | 184.631194 |
| `lake env lean Verify.lean` | 0 | 9.871590 |
| `lake env leanchecker -v MinimumOverlap Verify` | 0 | 5027.038570 |
| `python3 -B ../r2_verify.py` | 0 | 15.342338 |

The scan printed zero paths. Its exit code of 1 is ripgrep's result for zero matches. The build printed zero warnings. The matrix-only build took 598.515431 s, its dependency check took 16.565611 s, and its independent kernel replay took 1024.402218 s. A later checkpoint including the physical central comparison took 18.470497 s to build, 4.841893 s to inspect and 617.030091 s to replay. Each checkpoint command exited 0.

```sh
rg -a --hidden --no-ignore -l 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC' . --glob '!{.lake/**}'
```

## Source inventory

There are **760 Lean files and 58,183 lines**, including blank lines, in the project outside `.lake/`. The SHA-256 of `Verify.lean` is `2a79f98d0529c176079aea8dcbaa9a8d7ad29207077148e71194304bd612b7f4`.

| Source group | Files | Lines |
| --- | ---: | ---: |
| Dual | 25 | 16,214 |
| Leaves | 19 | 11,024 |
| Models | 93 | 4,435 |
| Residuals | 556 | 20,632 |
| Root and general proofs | 67 | 5,878 |

<details>
<summary>Exact final build output</summary>

```text
✔ [4380/4400] Built MinimumOverlap.Residuals.Full1.CertifiedEdges (25s)
✔ [4381/4400] Built MinimumOverlap.Residuals.Full3.CertifiedEdges (29s)
✔ [4382/4400] Built MinimumOverlap.Residuals.Full0.CertifiedEdges (38s)
✔ [4383/4400] Built MinimumOverlap.Residuals.Full2.CertifiedEdges (38s)
✔ [4384/4400] Built MinimumOverlap.Residuals.Full1.Rows45 (14s)
✔ [4385/4400] Built MinimumOverlap.Residuals.Full3.Rows50 (12s)
✔ [4386/4400] Built MinimumOverlap.Residuals.Full1.Rows0 (23s)
✔ [4387/4400] Built MinimumOverlap.Residuals.Full3.Rows0 (21s)
✔ [4388/4400] Built MinimumOverlap.Residuals.Full0.Rows62 (34s)
✔ [4389/4400] Built MinimumOverlap.Residuals.Full0.Rows0 (30s)
✔ [4390/4400] Built MinimumOverlap.Residuals.Leaf1 (7.4s)
✔ [4391/4400] Built MinimumOverlap.Residuals.Full2.Rows62 (33s)
✔ [4392/4400] Built MinimumOverlap.Residuals.Leaf0 (7.6s)
✔ [4393/4400] Built MinimumOverlap.Residuals.Full2.Rows0 (29s)
✔ [4394/4400] Built MinimumOverlap.Residuals.Leaf3 (55s)
✔ [4395/4400] Built MinimumOverlap.Residuals.Leaf2 (75s)
✔ [4396/4400] Built MinimumOverlap.Record (5.1s)
✔ [4397/4400] Built MinimumOverlap (5.1s)
ℹ [4399/4400] Built Verify (5.6s)
info: Verify.lean:11:0: MinimumOverlap.literal_lower_bound: [propext, Classical.choice, Quot.sound]
info: Verify.lean:12:0: MinimumOverlap.literal_lift_fails: [propext, Classical.choice, Quot.sound]
info: Verify.lean:13:0: MinimumOverlap.four_cells_corrected_peak: [propext, Classical.choice, Quot.sound]
info: Verify.lean:14:0: MinimumOverlap.interpolate: [propext, Classical.choice, Quot.sound]
info: Verify.lean:15:0: MinimumOverlap.discrete_nat_of_continuous: [propext, Classical.choice, Quot.sound]
info: Verify.lean:16:0: MinimumOverlap.symmetric_lag_subadditive: [propext, Classical.choice, Quot.sound]
info: Verify.lean:17:0: MinimumOverlap.profile_lag_inequalities: [propext, Classical.choice, Quot.sound]
info: Verify.lean:18:0: MinimumOverlap.Certificate.gram_certificate: [propext, Classical.choice, Quot.sound]
info: Verify.lean:19:0: MinimumOverlap.Certificate.FiveBins.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:20:0: MinimumOverlap.Certificate.OuterMatrix.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:21:0: MinimumOverlap.Certificate.R2.central_positive: [propext, Classical.choice, Quot.sound]
info: Verify.lean:22:0: MinimumOverlap.Certificate.R2.outer_floor: [propext, Classical.choice, Quot.sound]
info: Verify.lean:24:0: MinimumOverlap.Certificate.Dual.Coeffs.bump_value: [propext, Classical.choice, Quot.sound]
info: Verify.lean:25:0: MinimumOverlap.Certificate.Dual.Coeffs.box_upper: [propext, Classical.choice, Quot.sound]
info: Verify.lean:26:0: MinimumOverlap.Certificate.Dual.Packed.positiveCoefficients_code: [propext, Quot.sound]
info: Verify.lean:28:0: Verified dependencies of all 70 integer lag calculations.
info: Verify.lean:37:0: MinimumOverlap.grid_correlation: [propext, Classical.choice, Quot.sound]
info: Verify.lean:38:0: MinimumOverlap.grid_spin_energy: [propext, Classical.choice, Quot.sound]
info: Verify.lean:39:0: MinimumOverlap.profile_small_lag: [propext, Classical.choice, Quot.sound]
info: Verify.lean:40:0: MinimumOverlap.smooth_refine: [propext, Classical.choice, Quot.sound]
info: Verify.lean:41:0: MinimumOverlap.Certificate.odd_clique: [propext, Classical.choice, Quot.sound]
info: Verify.lean:42:0: MinimumOverlap.Certificate.GramRows.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:43:0: MinimumOverlap.Certificate.Leaf0.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:44:0: MinimumOverlap.Certificate.Leaf1.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:45:0: MinimumOverlap.Certificate.Leaf2.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:46:0: MinimumOverlap.Certificate.Leaf3.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:47:0: MinimumOverlap.Certificate.Leaf4.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:48:0: MinimumOverlap.Certificate.Leaf5.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:49:0: MinimumOverlap.Certificate.Leaf6.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:50:0: MinimumOverlap.Certificate.Leaf7.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:51:0: MinimumOverlap.Certificate.Leaf8.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:52:0: MinimumOverlap.Certificate.Leaf9.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:53:0: MinimumOverlap.Certificate.Leaf10.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:54:0: MinimumOverlap.Certificate.Leaf11.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:55:0: MinimumOverlap.Certificate.Leaf12.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:56:0: MinimumOverlap.Certificate.Leaf13.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:57:0: MinimumOverlap.Certificate.Leaf14.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:58:0: MinimumOverlap.Certificate.Leaf15.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:59:0: MinimumOverlap.Certificate.Leaf16.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:60:0: MinimumOverlap.Certificate.Leaf17.positive_semidefinite: [propext, Classical.choice, Quot.sound]
info: Verify.lean:61:0: MinimumOverlap.smooth_tent: [propext, Classical.choice, Quot.sound]
info: Verify.lean:62:0: MinimumOverlap.periodic_variance: [propext, Classical.choice, Quot.sound]
info: Verify.lean:63:0: MinimumOverlap.Certificate.Dual.Terms.packed_upper: [propext, Classical.choice, Quot.sound]
info: Verify.lean:64:0: MinimumOverlap.gridMoment_mean: [propext, Classical.choice, Quot.sound]
info: Verify.lean:65:0: MinimumOverlap.gridMoment_variance: [propext, Classical.choice, Quot.sound]
info: Verify.lean:66:0: MinimumOverlap.grid_bessel_bound: [propext, Classical.choice, Quot.sound]
info: Verify.lean:67:0: MinimumOverlap.deficit_interval: [propext, Classical.choice, Quot.sound]
info: Verify.lean:68:0: MinimumOverlap.weighted_grid_identity: [propext, Classical.choice, Quot.sound]
info: Verify.lean:69:0: MinimumOverlap.Certificate.Forms.nonneg_of_matrix: [propext, Classical.choice, Quot.sound]
info: Verify.lean:70:0: MinimumOverlap.Certificate.Forms.cut_nonnegative: [propext, Classical.choice, Quot.sound]
info: Verify.lean:71:0: MinimumOverlap.Certificate.Forms.model_pointwise: [propext, Classical.choice, Quot.sound]
info: Verify.lean:72:0: MinimumOverlap.Certificate.Dual.program_upper: [propext, Classical.choice, Quot.sound]
info: Verify.lean:73:0: MinimumOverlap.Certificate.Dual.R2.all_prices: [propext, Classical.choice, Quot.sound]
info: Verify.lean:74:0: MinimumOverlap.Certificate.Binding.source_price: [propext, Classical.choice, Quot.sound]
info: Verify.lean:75:0: MinimumOverlap.Certificate.Binding.mixture_upper: [propext, Classical.choice, Quot.sound]
info: Verify.lean:76:0: MinimumOverlap.Certificate.Binding.central_gap: [propext, Classical.choice, Quot.sound]
info: Verify.lean:78:0: MinimumOverlap.Certificate.Forms.model_expectation: [propext, Classical.choice, Quot.sound]
info: Verify.lean:79:0: MinimumOverlap.Certificate.Forms.diagonal_threshold: [propext, Classical.choice, Quot.sound]
info: Verify.lean:80:0: MinimumOverlap.Certificate.Source0.binding_bound: [propext, Classical.choice, Quot.sound]
info: Verify.lean:81:0: MinimumOverlap.Certificate.Source1.tuned_bound: [propext, Classical.choice, Quot.sound]
info: Verify.lean:82:0: Verified dependencies of all 19 source polynomial certificates.
info: Verify.lean:92:0: MinimumOverlap.continuous_lower_bound: [propext, Classical.choice, Quot.sound]
info: Verify.lean:93:0: MinimumOverlap.discrete_lower_bound: [propext, Classical.choice, Quot.sound]
Build completed successfully (4400 jobs).
```

</details>

<details>
<summary>Exact dependency output</summary>

```text
MinimumOverlap.literal_lower_bound: [propext, Classical.choice, Quot.sound]
MinimumOverlap.literal_lift_fails: [propext, Classical.choice, Quot.sound]
MinimumOverlap.four_cells_corrected_peak: [propext, Classical.choice, Quot.sound]
MinimumOverlap.interpolate: [propext, Classical.choice, Quot.sound]
MinimumOverlap.discrete_nat_of_continuous: [propext, Classical.choice, Quot.sound]
MinimumOverlap.symmetric_lag_subadditive: [propext, Classical.choice, Quot.sound]
MinimumOverlap.profile_lag_inequalities: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.gram_certificate: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.FiveBins.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.OuterMatrix.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.R2.central_positive: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.R2.outer_floor: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.Coeffs.bump_value: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.Coeffs.box_upper: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.Packed.positiveCoefficients_code: [propext, Quot.sound]
Verified dependencies of all 70 integer lag calculations.
MinimumOverlap.grid_correlation: [propext, Classical.choice, Quot.sound]
MinimumOverlap.grid_spin_energy: [propext, Classical.choice, Quot.sound]
MinimumOverlap.profile_small_lag: [propext, Classical.choice, Quot.sound]
MinimumOverlap.smooth_refine: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.odd_clique: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.GramRows.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf0.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf1.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf2.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf3.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf4.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf5.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf6.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf7.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf8.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf9.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf10.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf11.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf12.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf13.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf14.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf15.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf16.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Leaf17.positive_semidefinite: [propext, Classical.choice, Quot.sound]
MinimumOverlap.smooth_tent: [propext, Classical.choice, Quot.sound]
MinimumOverlap.periodic_variance: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.Terms.packed_upper: [propext, Classical.choice, Quot.sound]
MinimumOverlap.gridMoment_mean: [propext, Classical.choice, Quot.sound]
MinimumOverlap.gridMoment_variance: [propext, Classical.choice, Quot.sound]
MinimumOverlap.grid_bessel_bound: [propext, Classical.choice, Quot.sound]
MinimumOverlap.deficit_interval: [propext, Classical.choice, Quot.sound]
MinimumOverlap.weighted_grid_identity: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Forms.nonneg_of_matrix: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Forms.cut_nonnegative: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Forms.model_pointwise: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.program_upper: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Dual.R2.all_prices: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Binding.source_price: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Binding.mixture_upper: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Binding.central_gap: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Forms.model_expectation: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Forms.diagonal_threshold: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Source0.binding_bound: [propext, Classical.choice, Quot.sound]
MinimumOverlap.Certificate.Source1.tuned_bound: [propext, Classical.choice, Quot.sound]
Verified dependencies of all 19 source polynomial certificates.
MinimumOverlap.continuous_lower_bound: [propext, Classical.choice, Quot.sound]
MinimumOverlap.discrete_lower_bound: [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary>Exact independent kernel replay output</summary>

```text
replaying Verify
replaying MinimumOverlap
replaying MinimumOverlap.Deficit
replaying MinimumOverlap.SourceCover
replaying MinimumOverlap.PackedMatch
replaying MinimumOverlap.BindingNormalization
replaying MinimumOverlap.Dual
replaying MinimumOverlap.Cells
replaying MinimumOverlap.Lift
replaying MinimumOverlap.Lag
replaying MinimumOverlap.TunedData
replaying MinimumOverlap.LeafBounds
replaying MinimumOverlap.Refinement
replaying MinimumOverlap.Binding
replaying MinimumOverlap.BindingData
replaying MinimumOverlap.LagPayment
replaying MinimumOverlap.Forms
replaying MinimumOverlap.LeafModel
replaying MinimumOverlap.GramRows
replaying MinimumOverlap.Profile
replaying MinimumOverlap.OuterMatrix
replaying MinimumOverlap.Dual.Block6
replaying MinimumOverlap.Dual.Block4
replaying MinimumOverlap.Dual.Block0
replaying MinimumOverlap.Dual.Block2
replaying MinimumOverlap.Dual.Block5
replaying MinimumOverlap.Dual.Block7
replaying MinimumOverlap.Dual.Price
replaying MinimumOverlap.Dual.Block3
replaying MinimumOverlap.Dual.Block1
replaying MinimumOverlap.Dual.Base
replaying MinimumOverlap.Dual.Program
replaying MinimumOverlap.Dual.Moves
replaying MinimumOverlap.Dual.Prices.Block6
replaying MinimumOverlap.Dual.Prices.Block4
replaying MinimumOverlap.Dual.Prices.Block0
replaying MinimumOverlap.Dual.Prices.Block2
replaying MinimumOverlap.Dual.Prices.Block5
replaying MinimumOverlap.Dual.Prices.Block7
replaying MinimumOverlap.Dual.Prices.Block3
replaying MinimumOverlap.Dual.Prices.Block1
replaying MinimumOverlap.Dual.Prices.Block8
replaying MinimumOverlap.Dual.Prices.All
replaying MinimumOverlap.Dual.Block8
replaying MinimumOverlap.Dual.All
replaying MinimumOverlap.Dual.Linear
replaying MinimumOverlap.GridWindow
replaying MinimumOverlap.LargeResidual
replaying MinimumOverlap.PhysicalVariance
replaying MinimumOverlap.CutPacking
replaying MinimumOverlap.BindingClosure
replaying MinimumOverlap.FiveBins
replaying MinimumOverlap.Moment
replaying MinimumOverlap.BindingMixture
replaying MinimumOverlap.WeightedGrid
replaying MinimumOverlap.Packed
replaying MinimumOverlap.Central
replaying MinimumOverlap.PaidBound
replaying MinimumOverlap.PhaseGrid
replaying MinimumOverlap.Smoothing
replaying MinimumOverlap.Matrix
replaying MinimumOverlap.ScalarData
replaying MinimumOverlap.TunedClosure
replaying MinimumOverlap.Models.Source10
replaying MinimumOverlap.Models.Source0
replaying MinimumOverlap.Models.Source2
replaying MinimumOverlap.Models.Source12
replaying MinimumOverlap.Models.Source6
replaying MinimumOverlap.Models.Trees1.Block6
replaying MinimumOverlap.Models.Trees1.Block10
replaying MinimumOverlap.Models.Trees1.Block12
replaying MinimumOverlap.Models.Trees1.Block4
replaying MinimumOverlap.Models.Trees1.Block0
replaying MinimumOverlap.Models.Trees1.Block16
replaying MinimumOverlap.Models.Trees1.Block14
replaying MinimumOverlap.Models.Trees1.Block2
replaying MinimumOverlap.Models.Trees1.Block13
replaying MinimumOverlap.Models.Trees1.Block5
replaying MinimumOverlap.Models.Trees1.Block7
replaying MinimumOverlap.Models.Trees1.Block11
replaying MinimumOverlap.Models.Trees1.Block15
replaying MinimumOverlap.Models.Trees1.Block3
replaying MinimumOverlap.Models.Trees1.Block1
replaying MinimumOverlap.Models.Trees1.Block17
replaying MinimumOverlap.Models.Trees1.Block9
replaying MinimumOverlap.Models.Trees1.Block8
replaying MinimumOverlap.Models.Source16
replaying MinimumOverlap.Models.Trees0.Block6
replaying MinimumOverlap.Models.Trees0.Block10
replaying MinimumOverlap.Models.Trees0.Block12
replaying MinimumOverlap.Models.Trees0.Block4
replaying MinimumOverlap.Models.Trees0.Block0
replaying MinimumOverlap.Models.Trees0.Block16
replaying MinimumOverlap.Models.Trees0.Block14
replaying MinimumOverlap.Models.Trees0.Block2
replaying MinimumOverlap.Models.Trees0.Block13
replaying MinimumOverlap.Models.Trees0.Block5
replaying MinimumOverlap.Models.Trees0.Block7
replaying MinimumOverlap.Models.Trees0.Block11
replaying MinimumOverlap.Models.Trees0.Block15
replaying MinimumOverlap.Models.Trees0.Block3
replaying MinimumOverlap.Models.Trees0.Block1
replaying MinimumOverlap.Models.Trees0.Block17
replaying MinimumOverlap.Models.Trees0.Block19
replaying MinimumOverlap.Models.Trees0.Block20
replaying MinimumOverlap.Models.Trees0.Block9
replaying MinimumOverlap.Models.Trees0.Block22
replaying MinimumOverlap.Models.Trees0.Block18
replaying MinimumOverlap.Models.Trees0.Block8
replaying MinimumOverlap.Models.Trees0.Block23
replaying MinimumOverlap.Models.Trees0.Block21
replaying MinimumOverlap.Models.Source14
replaying MinimumOverlap.Models.Source4
replaying MinimumOverlap.Models.Source13
replaying MinimumOverlap.Models.Source3
replaying MinimumOverlap.Models.Source1
replaying MinimumOverlap.Models.Source11
replaying MinimumOverlap.Models.Source5
replaying MinimumOverlap.Models.Source15
replaying MinimumOverlap.Models.Source17
replaying MinimumOverlap.Models.Source7
replaying MinimumOverlap.Models.Source9
replaying MinimumOverlap.Models.Trees2.Block6
replaying MinimumOverlap.Models.Trees2.Block10
replaying MinimumOverlap.Models.Trees2.Block12
replaying MinimumOverlap.Models.Trees2.Block4
replaying MinimumOverlap.Models.Trees2.Block0
replaying MinimumOverlap.Models.Trees2.Block16
replaying MinimumOverlap.Models.Trees2.Block14
replaying MinimumOverlap.Models.Trees2.Block2
replaying MinimumOverlap.Models.Trees2.Block13
replaying MinimumOverlap.Models.Trees2.Block5
replaying MinimumOverlap.Models.Trees2.Block7
replaying MinimumOverlap.Models.Trees2.Block11
replaying MinimumOverlap.Models.Trees2.Block15
replaying MinimumOverlap.Models.Trees2.Block3
replaying MinimumOverlap.Models.Trees2.Block1
replaying MinimumOverlap.Models.Trees2.Block17
replaying MinimumOverlap.Models.Trees2.Block19
replaying MinimumOverlap.Models.Trees2.Block9
replaying MinimumOverlap.Models.Trees2.Block18
replaying MinimumOverlap.Models.Trees2.Block8
replaying MinimumOverlap.Models.Trees3.Block6
replaying MinimumOverlap.Models.Trees3.Block10
replaying MinimumOverlap.Models.Trees3.Block4
replaying MinimumOverlap.Models.Trees3.Block0
replaying MinimumOverlap.Models.Trees3.Block2
replaying MinimumOverlap.Models.Trees3.Block5
replaying MinimumOverlap.Models.Trees3.Block7
replaying MinimumOverlap.Models.Trees3.Block3
replaying MinimumOverlap.Models.Trees3.Block1
replaying MinimumOverlap.Models.Trees3.Block9
replaying MinimumOverlap.Models.Trees3.Block8
replaying MinimumOverlap.Models.Source8
replaying MinimumOverlap.Models.Source18
replaying MinimumOverlap.Models.All
replaying MinimumOverlap.PackingProof
replaying MinimumOverlap.BoundaryRows
replaying MinimumOverlap.Conclusion
replaying MinimumOverlap.Moving
replaying MinimumOverlap.Grid
replaying MinimumOverlap.Variance
replaying MinimumOverlap.SmallLag
replaying MinimumOverlap.Step
replaying MinimumOverlap.Leaves.Leaf16
replaying MinimumOverlap.Leaves.Leaf3
replaying MinimumOverlap.Leaves.Leaf1
replaying MinimumOverlap.Leaves.Leaf14
replaying MinimumOverlap.Leaves.Leaf5
replaying MinimumOverlap.Leaves.Leaf10
replaying MinimumOverlap.Leaves.Leaf12
replaying MinimumOverlap.Leaves.Leaf7
replaying MinimumOverlap.Leaves.Leaf15
replaying MinimumOverlap.Leaves.Leaf0
replaying MinimumOverlap.Leaves.Leaf2
replaying MinimumOverlap.Leaves.Leaf17
replaying MinimumOverlap.Leaves.Leaf6
replaying MinimumOverlap.Leaves.Leaf13
replaying MinimumOverlap.Leaves.Leaf11
replaying MinimumOverlap.Leaves.Leaf4
replaying MinimumOverlap.Leaves.Leaf8
replaying MinimumOverlap.Leaves.Leaf9
replaying MinimumOverlap.Leaves.All
replaying MinimumOverlap.Threshold
replaying MinimumOverlap.Normalization
replaying MinimumOverlap.PrimitiveSum
replaying MinimumOverlap.Residuals.Leaf16
replaying MinimumOverlap.Residuals.Leaf3
replaying MinimumOverlap.Residuals.Leaf1
replaying MinimumOverlap.Residuals.Leaf14
replaying MinimumOverlap.Residuals.Leaf5
replaying MinimumOverlap.Residuals.Leaf10
replaying MinimumOverlap.Residuals.Leaf12
replaying MinimumOverlap.Residuals.Leaf7
replaying MinimumOverlap.Residuals.Full1.Rows44
replaying MinimumOverlap.Residuals.Full1.EndpointBlock14
replaying MinimumOverlap.Residuals.Full1.EndpointBlock0
replaying MinimumOverlap.Residuals.Full1.Rows18
replaying MinimumOverlap.Residuals.Full1.Rows25
replaying MinimumOverlap.Residuals.Full1.Rows27
replaying MinimumOverlap.Residuals.Full1.EndpointBlock2
replaying MinimumOverlap.Residuals.Full1.EndpointBlock16
replaying MinimumOverlap.Residuals.Full1.EndpointBlock12
replaying MinimumOverlap.Residuals.Full1.Rows42
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock9
replaying MinimumOverlap.Residuals.Full1.Rows23
replaying MinimumOverlap.Residuals.Full1.EndpointBlock6
replaying MinimumOverlap.Residuals.Full1.ZeroGridSum
replaying MinimumOverlap.Residuals.Full1.EndpointBlock4
replaying MinimumOverlap.Residuals.Full1.Rows21
replaying MinimumOverlap.Residuals.Full1.Rows9
replaying MinimumOverlap.Residuals.Full1.Rows40
replaying MinimumOverlap.Residuals.Full1.EndpointBlock10
replaying MinimumOverlap.Residuals.Full1.Rows38
replaying MinimumOverlap.Residuals.Full1.EndpointBlock3
replaying MinimumOverlap.Residuals.Full1.Rows26
replaying MinimumOverlap.Residuals.Full1.EndpointBlock17
replaying MinimumOverlap.Residuals.Full1.EndpointBlock15
replaying MinimumOverlap.Residuals.Full1.Rows45
replaying MinimumOverlap.Residuals.Full1.Rows24
replaying MinimumOverlap.Residuals.Full1.EndpointBlock1
replaying MinimumOverlap.Residuals.Full1.Rows19
replaying MinimumOverlap.Residuals.Full1.Rows20
replaying MinimumOverlap.Residuals.Full1.EndpointBlock5
replaying MinimumOverlap.Residuals.Full1.EndpointBlock11
replaying MinimumOverlap.Residuals.Full1.Rows39
replaying MinimumOverlap.Residuals.Full1.CertifiedEdges
replaying MinimumOverlap.Residuals.Full1.Rows8
replaying MinimumOverlap.Residuals.Full1.Rows41
replaying MinimumOverlap.Residuals.Full1.Rows43
replaying MinimumOverlap.Residuals.Full1.EndpointBlock13
replaying MinimumOverlap.Residuals.Full1.EndpointBlock7
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock8
replaying MinimumOverlap.Residuals.Full1.Rows22
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock4
replaying MinimumOverlap.Residuals.Full1.Rows13
replaying MinimumOverlap.Residuals.Full1.Rows37
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock12
replaying MinimumOverlap.Residuals.Full1.Grid7
replaying MinimumOverlap.Residuals.Full1.Cache
replaying MinimumOverlap.Residuals.Full1.Rows6
replaying MinimumOverlap.Residuals.Full1.Steps1
replaying MinimumOverlap.Residuals.Full1.Rows4
replaying MinimumOverlap.Residuals.Full1.Steps3
replaying MinimumOverlap.Residuals.Full1.Grid5
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock10
replaying MinimumOverlap.Residuals.Full1.Rows35
replaying MinimumOverlap.Residuals.Full1.Rows11
replaying MinimumOverlap.Residuals.Full1.EndpointBlock9
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock6
replaying MinimumOverlap.Residuals.Full1.Rows15
replaying MinimumOverlap.Residuals.Full1.Check
replaying MinimumOverlap.Residuals.Full1.Rows28
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock2
replaying MinimumOverlap.Residuals.Full1.Steps7
replaying MinimumOverlap.Residuals.Full1.Rows0
replaying MinimumOverlap.Residuals.Full1.Rows31
replaying MinimumOverlap.Residuals.Full1.Grid1
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock14
replaying MinimumOverlap.Residuals.Full1.Grid3
replaying MinimumOverlap.Residuals.Full1.Rows33
replaying MinimumOverlap.Residuals.Full1.Steps5
replaying MinimumOverlap.Residuals.Full1.Rows2
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock0
replaying MinimumOverlap.Residuals.Full1.Rows17
replaying MinimumOverlap.Residuals.Full1.Grid4
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock11
replaying MinimumOverlap.Residuals.Full1.Rows34
replaying MinimumOverlap.Residuals.Full1.Steps2
replaying MinimumOverlap.Residuals.Full1.Rows5
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock7
replaying MinimumOverlap.Residuals.Full1.Rows10
replaying MinimumOverlap.Residuals.Full1.EndpointBlock8
replaying MinimumOverlap.Residuals.Full1.Rows12
replaying MinimumOverlap.Residuals.Full1.Windows
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock5
replaying MinimumOverlap.Residuals.Full1.Steps0
replaying MinimumOverlap.Residuals.Full1.Rows7
replaying MinimumOverlap.Residuals.Full1.Rows36
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock13
replaying MinimumOverlap.Residuals.Full1.Grid6
replaying MinimumOverlap.Residuals.Full1.Rows3
replaying MinimumOverlap.Residuals.Full1.Steps4
replaying MinimumOverlap.Residuals.Full1.Grid2
replaying MinimumOverlap.Residuals.Full1.Rows32
replaying MinimumOverlap.Residuals.Full1.Rows16
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock1
replaying MinimumOverlap.Residuals.Full1.Rows29
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock3
replaying MinimumOverlap.Residuals.Full1.Rows14
replaying MinimumOverlap.Residuals.Full1.Rows30
replaying MinimumOverlap.Residuals.Full1.Grid0
replaying MinimumOverlap.Residuals.Full1.ZeroGridBlock15
replaying MinimumOverlap.Residuals.Full1.Rows1
replaying MinimumOverlap.Residuals.Full1.Steps6
replaying MinimumOverlap.Residuals.Full6.Rows9
replaying MinimumOverlap.Residuals.Full6.Rows8
replaying MinimumOverlap.Residuals.Full6.Cache
replaying MinimumOverlap.Residuals.Full6.Rows6
replaying MinimumOverlap.Residuals.Full6.Steps1
replaying MinimumOverlap.Residuals.Full6.Rows4
replaying MinimumOverlap.Residuals.Full6.Check
replaying MinimumOverlap.Residuals.Full6.Rows0
replaying MinimumOverlap.Residuals.Full6.Grid1
replaying MinimumOverlap.Residuals.Full6.Rows2
replaying MinimumOverlap.Residuals.Full6.Rows5
replaying MinimumOverlap.Residuals.Full6.Rows10
replaying MinimumOverlap.Residuals.Full6.Windows
replaying MinimumOverlap.Residuals.Full6.Steps0
replaying MinimumOverlap.Residuals.Full6.Rows7
replaying MinimumOverlap.Residuals.Full6.Rows3
replaying MinimumOverlap.Residuals.Full6.Grid0
replaying MinimumOverlap.Residuals.Full6.Rows1
replaying MinimumOverlap.Residuals.Leaf15
replaying MinimumOverlap.Residuals.Leaf0
replaying MinimumOverlap.Residuals.Leaf2
replaying MinimumOverlap.Residuals.Leaf17
replaying MinimumOverlap.Residuals.Full0.Rows44
replaying MinimumOverlap.Residuals.Full0.EndpointBlock14
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock19
replaying MinimumOverlap.Residuals.Full0.EndpointBlock0
replaying MinimumOverlap.Residuals.Full0.Rows18
replaying MinimumOverlap.Residuals.Full0.Rows25
replaying MinimumOverlap.Residuals.Full0.Rows60
replaying MinimumOverlap.Residuals.Full0.Rows27
replaying MinimumOverlap.Residuals.Full0.Rows62
replaying MinimumOverlap.Residuals.Full0.EndpointBlock2
replaying MinimumOverlap.Residuals.Full0.EndpointBlock16
replaying MinimumOverlap.Residuals.Full0.Rows46
replaying MinimumOverlap.Residuals.Full0.Steps8
replaying MinimumOverlap.Residuals.Full0.EndpointBlock12
replaying MinimumOverlap.Residuals.Full0.Rows42
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock9
replaying MinimumOverlap.Residuals.Full0.Rows23
replaying MinimumOverlap.Residuals.Full0.EndpointBlock6
replaying MinimumOverlap.Residuals.Full0.ZeroGridSum
replaying MinimumOverlap.Residuals.Full0.Rows59
replaying MinimumOverlap.Residuals.Full0.EndpointBlock4
replaying MinimumOverlap.Residuals.Full0.Rows21
replaying MinimumOverlap.Residuals.Full0.Rows9
replaying MinimumOverlap.Residuals.Full0.Rows40
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock20
replaying MinimumOverlap.Residuals.Full0.Grid8
replaying MinimumOverlap.Residuals.Full0.EndpointBlock10
replaying MinimumOverlap.Residuals.Full0.Rows38
replaying MinimumOverlap.Residuals.Full0.EndpointBlock3
replaying MinimumOverlap.Residuals.Full0.Rows26
replaying MinimumOverlap.Residuals.Full0.Steps9
replaying MinimumOverlap.Residuals.Full0.Rows47
replaying MinimumOverlap.Residuals.Full0.EndpointBlock17
replaying MinimumOverlap.Residuals.Full0.EndpointBlock15
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock18
replaying MinimumOverlap.Residuals.Full0.Rows45
replaying MinimumOverlap.Residuals.Full0.Rows61
replaying MinimumOverlap.Residuals.Full0.Rows24
replaying MinimumOverlap.Residuals.Full0.EndpointBlock1
replaying MinimumOverlap.Residuals.Full0.Rows19
replaying MinimumOverlap.Residuals.Full0.Rows20
replaying MinimumOverlap.Residuals.Full0.Rows58
replaying MinimumOverlap.Residuals.Full0.EndpointBlock5
replaying MinimumOverlap.Residuals.Full0.Grid9
replaying MinimumOverlap.Residuals.Full0.EndpointBlock11
replaying MinimumOverlap.Residuals.Full0.Rows39
replaying MinimumOverlap.Residuals.Full0.CertifiedEdges
replaying MinimumOverlap.Residuals.Full0.Rows8
replaying MinimumOverlap.Residuals.Full0.Rows41
replaying MinimumOverlap.Residuals.Full0.Rows43
replaying MinimumOverlap.Residuals.Full0.EndpointBlock13
replaying MinimumOverlap.Residuals.Full0.EndpointBlock7
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock8
replaying MinimumOverlap.Residuals.Full0.Rows22
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock4
replaying MinimumOverlap.Residuals.Full0.Rows13
replaying MinimumOverlap.Residuals.Full0.Rows56
replaying MinimumOverlap.Residuals.Full0.Rows37
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock12
replaying MinimumOverlap.Residuals.Full0.Grid7
replaying MinimumOverlap.Residuals.Full0.EndpointBlock22
replaying MinimumOverlap.Residuals.Full0.Cache
replaying MinimumOverlap.Residuals.Full0.Rows6
replaying MinimumOverlap.Residuals.Full0.Steps1
replaying MinimumOverlap.Residuals.Full0.Rows4
replaying MinimumOverlap.Residuals.Full0.EndpointBlock20
replaying MinimumOverlap.Residuals.Full0.Steps3
replaying MinimumOverlap.Residuals.Full0.Grid5
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock10
replaying MinimumOverlap.Residuals.Full0.Rows35
replaying MinimumOverlap.Residuals.Full0.Rows11
replaying MinimumOverlap.Residuals.Full0.Rows54
replaying MinimumOverlap.Residuals.Full0.EndpointBlock9
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock6
replaying MinimumOverlap.Residuals.Full0.Rows15
replaying MinimumOverlap.Residuals.Full0.Rows50
replaying MinimumOverlap.Residuals.Full0.Check
replaying MinimumOverlap.Residuals.Full0.Rows28
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock2
replaying MinimumOverlap.Residuals.Full0.Steps7
replaying MinimumOverlap.Residuals.Full0.Grid10
replaying MinimumOverlap.Residuals.Full0.Rows49
replaying MinimumOverlap.Residuals.Full0.Rows0
replaying MinimumOverlap.Residuals.Full0.Rows31
replaying MinimumOverlap.Residuals.Full0.EndpointBlock19
replaying MinimumOverlap.Residuals.Full0.Grid1
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock14
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock16
replaying MinimumOverlap.Residuals.Full0.Grid3
replaying MinimumOverlap.Residuals.Full0.Rows33
replaying MinimumOverlap.Residuals.Full0.Steps5
replaying MinimumOverlap.Residuals.Full0.Rows2
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock0
replaying MinimumOverlap.Residuals.Full0.Rows17
replaying MinimumOverlap.Residuals.Full0.Rows52
replaying MinimumOverlap.Residuals.Full0.Grid4
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock11
replaying MinimumOverlap.Residuals.Full0.Rows34
replaying MinimumOverlap.Residuals.Full0.Steps2
replaying MinimumOverlap.Residuals.Full0.Rows5
replaying MinimumOverlap.Residuals.Full0.EndpointBlock21
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock7
replaying MinimumOverlap.Residuals.Full0.Rows55
replaying MinimumOverlap.Residuals.Full0.Rows10
replaying MinimumOverlap.Residuals.Full0.EndpointBlock8
replaying MinimumOverlap.Residuals.Full0.Rows57
replaying MinimumOverlap.Residuals.Full0.Rows12
replaying MinimumOverlap.Residuals.Full0.Windows
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock5
replaying MinimumOverlap.Residuals.Full0.Steps0
replaying MinimumOverlap.Residuals.Full0.EndpointBlock23
replaying MinimumOverlap.Residuals.Full0.Rows7
replaying MinimumOverlap.Residuals.Full0.Rows36
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock13
replaying MinimumOverlap.Residuals.Full0.Grid6
replaying MinimumOverlap.Residuals.Full0.Steps10
replaying MinimumOverlap.Residuals.Full0.Rows3
replaying MinimumOverlap.Residuals.Full0.Steps4
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock17
replaying MinimumOverlap.Residuals.Full0.Grid2
replaying MinimumOverlap.Residuals.Full0.Rows32
replaying MinimumOverlap.Residuals.Full0.Rows53
replaying MinimumOverlap.Residuals.Full0.Rows16
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock1
replaying MinimumOverlap.Residuals.Full0.Rows29
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock3
replaying MinimumOverlap.Residuals.Full0.Rows51
replaying MinimumOverlap.Residuals.Full0.Rows14
replaying MinimumOverlap.Residuals.Full0.Rows30
replaying MinimumOverlap.Residuals.Full0.EndpointBlock18
replaying MinimumOverlap.Residuals.Full0.Grid0
replaying MinimumOverlap.Residuals.Full0.ZeroGridBlock15
replaying MinimumOverlap.Residuals.Full0.Rows48
replaying MinimumOverlap.Residuals.Full0.Rows1
replaying MinimumOverlap.Residuals.Full0.Steps6
replaying MinimumOverlap.Residuals.Leaf6
replaying MinimumOverlap.Residuals.Leaf13
replaying MinimumOverlap.Residuals.Leaf11
replaying MinimumOverlap.Residuals.Leaf4
replaying MinimumOverlap.Residuals.Leaf8
replaying MinimumOverlap.Residuals.Full5.Rows9
replaying MinimumOverlap.Residuals.Full5.Rows8
replaying MinimumOverlap.Residuals.Full5.Cache
replaying MinimumOverlap.Residuals.Full5.Rows6
replaying MinimumOverlap.Residuals.Full5.Steps1
replaying MinimumOverlap.Residuals.Full5.Rows4
replaying MinimumOverlap.Residuals.Full5.Rows11
replaying MinimumOverlap.Residuals.Full5.Check
replaying MinimumOverlap.Residuals.Full5.Rows0
replaying MinimumOverlap.Residuals.Full5.Grid1
replaying MinimumOverlap.Residuals.Full5.Rows2
replaying MinimumOverlap.Residuals.Full5.Steps2
replaying MinimumOverlap.Residuals.Full5.Rows5
replaying MinimumOverlap.Residuals.Full5.Rows10
replaying MinimumOverlap.Residuals.Full5.Rows12
replaying MinimumOverlap.Residuals.Full5.Windows
replaying MinimumOverlap.Residuals.Full5.Steps0
replaying MinimumOverlap.Residuals.Full5.Rows7
replaying MinimumOverlap.Residuals.Full5.Rows3
replaying MinimumOverlap.Residuals.Full5.Grid2
replaying MinimumOverlap.Residuals.Full5.Grid0
replaying MinimumOverlap.Residuals.Full5.Rows1
replaying MinimumOverlap.Residuals.Full2.Rows44
replaying MinimumOverlap.Residuals.Full2.EndpointBlock14
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock19
replaying MinimumOverlap.Residuals.Full2.EndpointBlock0
replaying MinimumOverlap.Residuals.Full2.Rows18
replaying MinimumOverlap.Residuals.Full2.Rows25
replaying MinimumOverlap.Residuals.Full2.Rows60
replaying MinimumOverlap.Residuals.Full2.Rows27
replaying MinimumOverlap.Residuals.Full2.Rows62
replaying MinimumOverlap.Residuals.Full2.EndpointBlock2
replaying MinimumOverlap.Residuals.Full2.EndpointBlock16
replaying MinimumOverlap.Residuals.Full2.Rows46
replaying MinimumOverlap.Residuals.Full2.Steps8
replaying MinimumOverlap.Residuals.Full2.EndpointBlock12
replaying MinimumOverlap.Residuals.Full2.Rows42
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock9
replaying MinimumOverlap.Residuals.Full2.Rows23
replaying MinimumOverlap.Residuals.Full2.EndpointBlock6
replaying MinimumOverlap.Residuals.Full2.ZeroGridSum
replaying MinimumOverlap.Residuals.Full2.Rows59
replaying MinimumOverlap.Residuals.Full2.EndpointBlock4
replaying MinimumOverlap.Residuals.Full2.Rows21
replaying MinimumOverlap.Residuals.Full2.Rows9
replaying MinimumOverlap.Residuals.Full2.Rows40
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock20
replaying MinimumOverlap.Residuals.Full2.Grid8
replaying MinimumOverlap.Residuals.Full2.EndpointBlock10
replaying MinimumOverlap.Residuals.Full2.Rows38
replaying MinimumOverlap.Residuals.Full2.EndpointBlock3
replaying MinimumOverlap.Residuals.Full2.Rows26
replaying MinimumOverlap.Residuals.Full2.Steps9
replaying MinimumOverlap.Residuals.Full2.Rows47
replaying MinimumOverlap.Residuals.Full2.EndpointBlock17
replaying MinimumOverlap.Residuals.Full2.EndpointBlock15
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock18
replaying MinimumOverlap.Residuals.Full2.Rows45
replaying MinimumOverlap.Residuals.Full2.Rows61
replaying MinimumOverlap.Residuals.Full2.Rows24
replaying MinimumOverlap.Residuals.Full2.EndpointBlock1
replaying MinimumOverlap.Residuals.Full2.Rows19
replaying MinimumOverlap.Residuals.Full2.Rows20
replaying MinimumOverlap.Residuals.Full2.Rows58
replaying MinimumOverlap.Residuals.Full2.EndpointBlock5
replaying MinimumOverlap.Residuals.Full2.Grid9
replaying MinimumOverlap.Residuals.Full2.EndpointBlock11
replaying MinimumOverlap.Residuals.Full2.Rows39
replaying MinimumOverlap.Residuals.Full2.CertifiedEdges
replaying MinimumOverlap.Residuals.Full2.Rows8
replaying MinimumOverlap.Residuals.Full2.Rows41
replaying MinimumOverlap.Residuals.Full2.Rows43
replaying MinimumOverlap.Residuals.Full2.EndpointBlock13
replaying MinimumOverlap.Residuals.Full2.EndpointBlock7
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock8
replaying MinimumOverlap.Residuals.Full2.Rows22
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock4
replaying MinimumOverlap.Residuals.Full2.Rows13
replaying MinimumOverlap.Residuals.Full2.Rows56
replaying MinimumOverlap.Residuals.Full2.Rows37
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock12
replaying MinimumOverlap.Residuals.Full2.Grid7
replaying MinimumOverlap.Residuals.Full2.Cache
replaying MinimumOverlap.Residuals.Full2.Rows6
replaying MinimumOverlap.Residuals.Full2.Steps1
replaying MinimumOverlap.Residuals.Full2.Rows4
replaying MinimumOverlap.Residuals.Full2.Steps3
replaying MinimumOverlap.Residuals.Full2.Grid5
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock10
replaying MinimumOverlap.Residuals.Full2.Rows35
replaying MinimumOverlap.Residuals.Full2.Rows11
replaying MinimumOverlap.Residuals.Full2.Rows54
replaying MinimumOverlap.Residuals.Full2.EndpointBlock9
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock6
replaying MinimumOverlap.Residuals.Full2.Rows15
replaying MinimumOverlap.Residuals.Full2.Rows50
replaying MinimumOverlap.Residuals.Full2.Check
replaying MinimumOverlap.Residuals.Full2.Rows28
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock2
replaying MinimumOverlap.Residuals.Full2.Steps7
replaying MinimumOverlap.Residuals.Full2.Grid10
replaying MinimumOverlap.Residuals.Full2.Rows49
replaying MinimumOverlap.Residuals.Full2.Rows0
replaying MinimumOverlap.Residuals.Full2.Rows31
replaying MinimumOverlap.Residuals.Full2.EndpointBlock19
replaying MinimumOverlap.Residuals.Full2.Grid1
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock14
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock16
replaying MinimumOverlap.Residuals.Full2.Grid3
replaying MinimumOverlap.Residuals.Full2.Rows33
replaying MinimumOverlap.Residuals.Full2.Steps5
replaying MinimumOverlap.Residuals.Full2.Rows2
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock0
replaying MinimumOverlap.Residuals.Full2.Rows17
replaying MinimumOverlap.Residuals.Full2.Rows52
replaying MinimumOverlap.Residuals.Full2.Grid4
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock11
replaying MinimumOverlap.Residuals.Full2.Rows34
replaying MinimumOverlap.Residuals.Full2.Steps2
replaying MinimumOverlap.Residuals.Full2.Rows5
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock7
replaying MinimumOverlap.Residuals.Full2.Rows55
replaying MinimumOverlap.Residuals.Full2.Rows10
replaying MinimumOverlap.Residuals.Full2.EndpointBlock8
replaying MinimumOverlap.Residuals.Full2.Rows57
replaying MinimumOverlap.Residuals.Full2.Rows12
replaying MinimumOverlap.Residuals.Full2.Windows
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock5
replaying MinimumOverlap.Residuals.Full2.Steps0
replaying MinimumOverlap.Residuals.Full2.Rows7
replaying MinimumOverlap.Residuals.Full2.Rows36
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock13
replaying MinimumOverlap.Residuals.Full2.Grid6
replaying MinimumOverlap.Residuals.Full2.Steps10
replaying MinimumOverlap.Residuals.Full2.Rows3
replaying MinimumOverlap.Residuals.Full2.Steps4
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock17
replaying MinimumOverlap.Residuals.Full2.Grid2
replaying MinimumOverlap.Residuals.Full2.Rows32
replaying MinimumOverlap.Residuals.Full2.Rows53
replaying MinimumOverlap.Residuals.Full2.Rows16
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock1
replaying MinimumOverlap.Residuals.Full2.Rows29
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock3
replaying MinimumOverlap.Residuals.Full2.Rows51
replaying MinimumOverlap.Residuals.Full2.Rows14
replaying MinimumOverlap.Residuals.Full2.Rows30
replaying MinimumOverlap.Residuals.Full2.EndpointBlock18
replaying MinimumOverlap.Residuals.Full2.Grid0
replaying MinimumOverlap.Residuals.Full2.ZeroGridBlock15
replaying MinimumOverlap.Residuals.Full2.Rows48
replaying MinimumOverlap.Residuals.Full2.Rows1
replaying MinimumOverlap.Residuals.Full2.Steps6
replaying MinimumOverlap.Residuals.Full3.Rows44
replaying MinimumOverlap.Residuals.Full3.EndpointBlock0
replaying MinimumOverlap.Residuals.Full3.Rows18
replaying MinimumOverlap.Residuals.Full3.Rows25
replaying MinimumOverlap.Residuals.Full3.Rows27
replaying MinimumOverlap.Residuals.Full3.EndpointBlock2
replaying MinimumOverlap.Residuals.Full3.Rows46
replaying MinimumOverlap.Residuals.Full3.Steps8
replaying MinimumOverlap.Residuals.Full3.Rows42
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock9
replaying MinimumOverlap.Residuals.Full3.Rows23
replaying MinimumOverlap.Residuals.Full3.EndpointBlock6
replaying MinimumOverlap.Residuals.Full3.ZeroGridSum
replaying MinimumOverlap.Residuals.Full3.EndpointBlock4
replaying MinimumOverlap.Residuals.Full3.Rows21
replaying MinimumOverlap.Residuals.Full3.Rows9
replaying MinimumOverlap.Residuals.Full3.Rows40
replaying MinimumOverlap.Residuals.Full3.Grid8
replaying MinimumOverlap.Residuals.Full3.EndpointBlock10
replaying MinimumOverlap.Residuals.Full3.Rows38
replaying MinimumOverlap.Residuals.Full3.EndpointBlock3
replaying MinimumOverlap.Residuals.Full3.Rows26
replaying MinimumOverlap.Residuals.Full3.Rows47
replaying MinimumOverlap.Residuals.Full3.Rows45
replaying MinimumOverlap.Residuals.Full3.Rows24
replaying MinimumOverlap.Residuals.Full3.EndpointBlock1
replaying MinimumOverlap.Residuals.Full3.Rows19
replaying MinimumOverlap.Residuals.Full3.Rows20
replaying MinimumOverlap.Residuals.Full3.EndpointBlock5
replaying MinimumOverlap.Residuals.Full3.Rows39
replaying MinimumOverlap.Residuals.Full3.CertifiedEdges
replaying MinimumOverlap.Residuals.Full3.Rows8
replaying MinimumOverlap.Residuals.Full3.Rows41
replaying MinimumOverlap.Residuals.Full3.Rows43
replaying MinimumOverlap.Residuals.Full3.EndpointBlock7
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock8
replaying MinimumOverlap.Residuals.Full3.Rows22
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock4
replaying MinimumOverlap.Residuals.Full3.Rows13
replaying MinimumOverlap.Residuals.Full3.Rows37
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock12
replaying MinimumOverlap.Residuals.Full3.Grid7
replaying MinimumOverlap.Residuals.Full3.Cache
replaying MinimumOverlap.Residuals.Full3.Rows6
replaying MinimumOverlap.Residuals.Full3.Steps1
replaying MinimumOverlap.Residuals.Full3.Rows4
replaying MinimumOverlap.Residuals.Full3.Steps3
replaying MinimumOverlap.Residuals.Full3.Grid5
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock10
replaying MinimumOverlap.Residuals.Full3.Rows35
replaying MinimumOverlap.Residuals.Full3.Rows11
replaying MinimumOverlap.Residuals.Full3.EndpointBlock9
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock6
replaying MinimumOverlap.Residuals.Full3.Rows15
replaying MinimumOverlap.Residuals.Full3.Rows50
replaying MinimumOverlap.Residuals.Full3.Check
replaying MinimumOverlap.Residuals.Full3.Rows28
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock2
replaying MinimumOverlap.Residuals.Full3.Steps7
replaying MinimumOverlap.Residuals.Full3.Rows49
replaying MinimumOverlap.Residuals.Full3.Rows0
replaying MinimumOverlap.Residuals.Full3.Rows31
replaying MinimumOverlap.Residuals.Full3.Grid1
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock14
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock16
replaying MinimumOverlap.Residuals.Full3.Grid3
replaying MinimumOverlap.Residuals.Full3.Rows33
replaying MinimumOverlap.Residuals.Full3.Steps5
replaying MinimumOverlap.Residuals.Full3.Rows2
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock0
replaying MinimumOverlap.Residuals.Full3.Rows17
replaying MinimumOverlap.Residuals.Full3.Grid4
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock11
replaying MinimumOverlap.Residuals.Full3.Rows34
replaying MinimumOverlap.Residuals.Full3.Steps2
replaying MinimumOverlap.Residuals.Full3.Rows5
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock7
replaying MinimumOverlap.Residuals.Full3.Rows10
replaying MinimumOverlap.Residuals.Full3.EndpointBlock8
replaying MinimumOverlap.Residuals.Full3.Rows12
replaying MinimumOverlap.Residuals.Full3.Windows
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock5
replaying MinimumOverlap.Residuals.Full3.Steps0
replaying MinimumOverlap.Residuals.Full3.Rows7
replaying MinimumOverlap.Residuals.Full3.Rows36
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock13
replaying MinimumOverlap.Residuals.Full3.Grid6
replaying MinimumOverlap.Residuals.Full3.Rows3
replaying MinimumOverlap.Residuals.Full3.Steps4
replaying MinimumOverlap.Residuals.Full3.Grid2
replaying MinimumOverlap.Residuals.Full3.Rows32
replaying MinimumOverlap.Residuals.Full3.Rows16
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock1
replaying MinimumOverlap.Residuals.Full3.Rows29
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock3
replaying MinimumOverlap.Residuals.Full3.Rows14
replaying MinimumOverlap.Residuals.Full3.Rows30
replaying MinimumOverlap.Residuals.Full3.Grid0
replaying MinimumOverlap.Residuals.Full3.ZeroGridBlock15
replaying MinimumOverlap.Residuals.Full3.Rows48
replaying MinimumOverlap.Residuals.Full3.Rows1
replaying MinimumOverlap.Residuals.Full3.Steps6
replaying MinimumOverlap.Residuals.Leaf9
replaying MinimumOverlap.Residuals.Full4.Rows9
replaying MinimumOverlap.Residuals.Full4.Rows8
replaying MinimumOverlap.Residuals.Full4.Rows13
replaying MinimumOverlap.Residuals.Full4.Cache
replaying MinimumOverlap.Residuals.Full4.Rows6
replaying MinimumOverlap.Residuals.Full4.Steps1
replaying MinimumOverlap.Residuals.Full4.Rows4
replaying MinimumOverlap.Residuals.Full4.Rows11
replaying MinimumOverlap.Residuals.Full4.Rows15
replaying MinimumOverlap.Residuals.Full4.Check
replaying MinimumOverlap.Residuals.Full4.Rows0
replaying MinimumOverlap.Residuals.Full4.Grid1
replaying MinimumOverlap.Residuals.Full4.Rows2
replaying MinimumOverlap.Residuals.Full4.Rows17
replaying MinimumOverlap.Residuals.Full4.Steps2
replaying MinimumOverlap.Residuals.Full4.Rows5
replaying MinimumOverlap.Residuals.Full4.Rows10
replaying MinimumOverlap.Residuals.Full4.Rows12
replaying MinimumOverlap.Residuals.Full4.Windows
replaying MinimumOverlap.Residuals.Full4.Steps0
replaying MinimumOverlap.Residuals.Full4.Rows7
replaying MinimumOverlap.Residuals.Full4.Rows3
replaying MinimumOverlap.Residuals.Full4.Grid2
replaying MinimumOverlap.Residuals.Full4.Rows16
replaying MinimumOverlap.Residuals.Full4.Rows14
replaying MinimumOverlap.Residuals.Full4.Grid0
replaying MinimumOverlap.Residuals.Full4.Rows1
replaying MinimumOverlap.Residuals.Leaf18
replaying MinimumOverlap.Residuals.Outer
replaying MinimumOverlap.Hex
replaying MinimumOverlap.LeafEntries
replaying MinimumOverlap.LeafExpectation
replaying MinimumOverlap.GridSegments
replaying MinimumOverlap.PhaseRows
replaying MinimumOverlap.SourceCuts
replaying MinimumOverlap.RowEvaluation
replaying MinimumOverlap.DigitIdentity
replaying MinimumOverlap.CutTotals
replaying MinimumOverlap.Record
replaying MinimumOverlap.Literal
replaying MinimumOverlap.Scalar
replaying MinimumOverlap.Hats
replaying MinimumOverlap.Clique
replaying MinimumOverlap.NoCutsResidual
replaying MinimumOverlap.Boundary
replaying MinimumOverlap.DualSound
replaying MinimumOverlap.Weighted
```

</details>

### Independent Python replay

```text
PASS 3 SHA-256 pins, 19 exact integer matrix proofs; Samar floor 0.3806359418554163650082545
PASS entire h interval [0,1]; binding source leaf has 70 central-lag pieces
Minimum contradiction margin >= 0.0000000000000006835926
Certified 380635951724713/1000000000000000 = 0.380635951724713
Elapsed 14964 ms
```
