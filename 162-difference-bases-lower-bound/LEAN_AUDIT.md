# Track 162 Lean audit

The project proves all three requested R3 bounds in [MainTheorems.lean](lean/DiffBases/MainTheorems.lean). The unchanged [Verify.lean](lean/Verify.lean) checks their exact types and reports `propext`, `Classical.choice` and `Quot.sound` for each one. The independent Lean kernel checker replayed all 135 compiled project modules and exited 0.

## Proof of the two density exclusions

1. **Place the candidate.** `InputSoundness` selects one of the 50 closed angular branches for each type of density and proves the rounding direction of the scalar inputs. `PeakInputs` locates an actual maximizing window. `SeedState` and `SeedProjection` recover its probability law, mass and centered second moment. The two theorems in `Candidate` use the actual peak and relative variance to find the accepted leaf containing that pair. The density, the seed and the branch stay the same throughout.
2. **Prove the branch caps.** `HarmonicInputs` checks the rational sine bounds through mode 19. `KernelCurvature` certifies the two quadratic lower bounds and `SlopeSoundness` checks each stored affine slope against its pointwise quintic gap. `PrunedKernel` certifies nonnegativity on the full interval `[-1.32,1.32]`. `KernelRanges` covers the 25 shifted support kernels and the six nonharmonic overlap kernels, including continuous interpolation between checked nodes. `ProjectedCaps`, `ProjectedSupport` and `SeedOverlap` apply the encoded caps and all nine overlap bounds to the intended measures. `BranchArcs` and `PhysicalConcentric` supply the mass bounds on actual arcs.
3. **Rule out each witness.** `SimpleLeaves` rejects the direct comparisons. `ProbeRejection` combines the Markov seed bound, radius interpolation, the four-part pair decomposition and the residual charge, including the alternative overlap baseline. `SingleRejection` combines both inner estimates, the exact twelve-shell cover, the tail and the repeated-convolution bound. `ProbeProgram` and `SingleProgram` identify the resulting comparisons with the frozen executable tests. The tables contain 2,156 single-radius leaves, 1,426 probe leaves, 484 direct local-cap leaves, 81 direct peak leaves and four clipped-empty leaves.
4. **Conclude the three bounds.** `MainTheorems` proves both density exclusions. `HeadlineReductions` and the existing thickening and finite-range reductions give the integer statements. The umbrella module exports the three names used in `Verify.lean`.

### A rounding condition used in the proof

At the fixed-point radius `x = 1` (real radius `10⁻¹⁴`), Lean computes `dist line00 (2*x) = -2` and `moment line00 x = -49999999999997`. This radius lies outside the selected replay calls. `ReplayDomain` records the conditions that make division sound, including positivity of the distance denominator where the moment is used. Four new domain-check modules verify the conditions across all 100 branch trees. `DomainLocation` and `DomainResults` prove them for the same accepted witness that contains the candidate.

## Final verification, December 5, 2026

All commands ran in the track's `lean` directory with the pinned Lean v4.34.0 toolchain. The eight protected certificate sources and their eight compiled module objects, the build configuration, the toolchain specification and `Verify.lean` matched their pre-work SHA-256 digests and modification times.

### Project source and cache checks

The scan covers every project-owned `.lean` file, including the root verification files, excluding `.lake` and `.git`. It counts each of the nine requested literal strings. The scan and the protected-file comparison exited 0.

```text
137 project-owned Lean files scanned
'sorry': 0
'admit': 0
'axiom ': 0
'native_decide': 0
'implemented_by': 0
'unsafe': 0
'opaque ': 0
'partial ': 0
'extern ': 0
0 forbidden-token matches
19 protected source, configuration and compiled files compared by SHA-256 and modification time
0 protected files changed
```

### Default build

`/Users/user/.elan/bin/lake build` exited 0 with zero warnings.

```text
✔ [3304/3308] Built DiffBases.SingleProgram (11s)
✔ [3305/3308] Built DiffBases.SingleRejection (6.8s)
✔ [3306/3308] Built DiffBases.MainTheorems (6.5s)
✔ [3307/3308] Built DiffBases (5.2s)
Build completed successfully (3308 jobs).
```

### Unchanged public theorem check

`/Users/user/.elan/bin/lake env lean Verify.lean` exited 0.

```text
'DiffBases.difference_basis_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.autocorrelation_1c_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.restricted_ruler_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent replay of the final build

`/Users/user/.elan/bin/lake env leanchecker -v DiffBases` exited 0. Its output lists all 135 project modules. The module names match both the Lean source tree and the compiled module objects.

```text
replaying DiffBases
replaying DiffBases.DensityMeasure
replaying DiffBases.Thickening
replaying DiffBases.FiniteLeech
replaying DiffBases.HeadlineReductions
replaying DiffBases.SingleRejection
replaying DiffBases.Candidate
replaying DiffBases.ProbePayment
replaying DiffBases.ProbeOuter
replaying DiffBases.ContinuousFourier
replaying DiffBases.SpectralPruning
replaying DiffBases.LeafBounds
replaying DiffBases.MassCaps
replaying DiffBases.ShellCover
replaying DiffBases.ProbeCombination
replaying DiffBases.OverlapKernelParameters
replaying DiffBases.HarmonicInputs
replaying DiffBases.SecondInner
replaying DiffBases.ProbeRejection
replaying DiffBases.SupportKernelChecks
replaying DiffBases.BaselineCopies
replaying DiffBases.SingleDomainFacts
replaying DiffBases.DiameterReplayDomains2
replaying DiffBases.LineModeData
replaying DiffBases.ProbeProgram
replaying DiffBases.ProbeDomainFacts
replaying DiffBases.InnerWindow
replaying DiffBases.SeedProjection
replaying DiffBases.ProjectedCaps
replaying DiffBases.PrunedOverlap
replaying DiffBases.SlopeSoundness
replaying DiffBases.ProbeWindow
replaying DiffBases.ProbeRounding
replaying DiffBases.ProjectedLaws
replaying DiffBases.Harmonics
replaying DiffBases.BranchArcs
replaying DiffBases.RemoteCharge
replaying DiffBases.CliqueKernel
replaying DiffBases.Pruning
replaying DiffBases.SingleValues
replaying DiffBases.Kernels
replaying DiffBases.Branches
replaying DiffBases.SupportKernelData
replaying DiffBases.WindowBalance
replaying DiffBases.KernelGrid
replaying DiffBases.ModeBudget
replaying DiffBases.LineReplayDomains
replaying DiffBases.SeedLower
replaying DiffBases.DistanceSoundness
replaying DiffBases.ProbeDecomposition
replaying DiffBases.DiameterReplayDomains3
replaying DiffBases.PrunedArc
replaying DiffBases.SingleSpill
replaying DiffBases.ShellRates
replaying DiffBases.DiameterReplayDomains1
replaying DiffBases.SupportKernelParameters
replaying DiffBases.PhysicalConcentric
replaying DiffBases.ResidualCharge
replaying DiffBases.ProbeLagRate
replaying DiffBases.InputSoundness
replaying DiffBases.Coverage
replaying DiffBases.SupportPosition
replaying DiffBases.PrunedKernelData
replaying DiffBases.SeedOverlap
replaying DiffBases.TrigEnclosures
replaying DiffBases.ProbeInnerBound
replaying DiffBases.KernelQuadratic
replaying DiffBases.DomainLocation
replaying DiffBases.SeedGap
replaying DiffBases.KernelCurvature
replaying DiffBases.CreditSoundness
replaying DiffBases.LagMoment
replaying DiffBases.CenteredTransport
replaying DiffBases.PrunedKernel
replaying DiffBases.MainTheorems
replaying DiffBases.GridArithmetic
replaying DiffBases.ConvolutionCharge
replaying DiffBases.OverlapKernelData
replaying DiffBases.CosineBounds
replaying DiffBases.GridCertificate
replaying DiffBases.SupportModeData
replaying DiffBases.SeedPairs
replaying DiffBases.PhysicalArc
replaying DiffBases.KernelCatalog
replaying DiffBases.SinglePayment
replaying DiffBases.ConcentricSoundness
replaying DiffBases.SeedState
replaying DiffBases.KernelSpectral
replaying DiffBases.OverlapKernelChecks
replaying DiffBases.GridParameters
replaying DiffBases.TrialFrequency
replaying DiffBases.KernelRanges
replaying DiffBases.LagConfiguration
replaying DiffBases.ArcMoments
replaying DiffBases.ReplaySoundness
replaying DiffBases.LagCost
replaying DiffBases.SingleProgram
replaying DiffBases.Window
replaying DiffBases.SimpleLeaves
replaying DiffBases.Empirical
replaying DiffBases.PeriodicModeData
replaying DiffBases.ArcSoundness
replaying DiffBases.ReplayDomain
replaying DiffBases.KernelInterpolation
replaying DiffBases.Bernstein
replaying DiffBases.GridPolynomial
replaying DiffBases.ArcLaws
replaying DiffBases.Certificate.Bounds
replaying DiffBases.Certificate.LineData
replaying DiffBases.Certificate.Replay
replaying DiffBases.Certificate.LineChecks
replaying DiffBases.Certificate.DiameterData
replaying DiffBases.Certificate.DiameterChecks2
replaying DiffBases.Certificate.Results
replaying DiffBases.Certificate.DiameterChecks3
replaying DiffBases.Certificate.DiameterChecks1
replaying DiffBases.PeriodicOverlap
replaying DiffBases.CliqueGeometry
replaying DiffBases.CircleWindow
replaying DiffBases.ConvolutionRates
replaying DiffBases.PrunedKernelChecks
replaying DiffBases.DomainResults
replaying DiffBases.BaselinePayment
replaying DiffBases.MeanSplit
replaying DiffBases.KernelBudgets
replaying DiffBases.SingleLagRate
replaying DiffBases.SingleRounding
replaying DiffBases.ProbeEstimates
replaying DiffBases.Reductions
replaying DiffBases.ProjectedSupport
replaying DiffBases.SpillGeometry
replaying DiffBases.PrunedKernelParameters
replaying DiffBases.GridSteps
replaying DiffBases.SingleInnerBound
replaying DiffBases.PeakInputs
```

## Requested interfaces

The following three declarations are the acceptance criteria. The declarations in this block are specifications. The executable interface checks live in `lean/Verify.lean`.

```lean
open MeasureTheory Set

theorem difference_basis_lower_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a - b = k) :
    (9737931 : ℝ) * n < 4000000 * (A.card : ℝ)^2

theorem autocorrelation_1c_upper_bound (f : ℝ → ℝ)
    (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hint : ∫ x, f x = 1) (hf_int : Integrable f) (m : ℝ)
    (hfloor : ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ ∫ x, f x * f (x+t)) :
    m < (4000000 : ℝ) / 9737931

theorem restricted_ruler_lower_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a - b = k) :
    (24347 : ℝ) * n < 10000 * (A.card : ℝ)^2
```

## Mathematical results

* `Coverage`, `FiniteLeech`, and `TrialFrequency` prove the finite Fourier inequality by summing a nonnegative function over representatives of all signed differences. They give the unconditional strict bound `2.434467256421 * (n + 1/2) < |A|²`. It implies the requested unrestricted constant for every `1 ≤ n ≤ 78563` and the requested restricted constant for every `1 ≤ n ≤ 5229`. Both finite ranges admit arbitrary diameter.
* `ContinuousFourier` and `Reductions` prove `m < 1000000000000 / 2434467256421` for every nonnegative integrable density of mass one with an almost-everywhere floor on the interval. The modules also prove the Fourier deficit identity for the excess correlation above the interval baseline. `TrialFrequency` certifies the period and first-mode budgets at the rational frequency `4493409457909 / 1000000000000`. `Branches` places the actual Fourier amplitude and residual of a density into one of the 50 closed angular intervals.
* `Thickening` gives a unit-mass measurable integrable density with autocorrelation floor `n / |A|²` at **every** lag in the closed interval. Each mark contributes height `n / |A|` on an interval of width `1/n`. Under the restricted-ruler hypothesis the support lies in `[0,1+1/n]`. `Reductions` proves that the two corresponding density exclusions suffice for the integer headlines, including the small-ruler case.
* `Pruning` preserves all one-site masses and all distinct short pair masses simultaneously by representing their vector in the convex hull of those of unit-diameter finite laws. `Empirical` integrates a finite sample from an arbitrary probability measure. Off-diagonal sample pairs have exactly the product law, so their bias factor is `1-1/n`. This yields a transfer theorem for integrable one-site tests and integrable two-site tests that vanish on the diagonal and beyond distance one. It applies to measures with atoms. `SpectralPruning` applies this result to a family of frequencies. `DensityMeasure` connects the density floor to the required short-lag budgets.
* `Window` and `CircleWindow` establish existence of a circular maximum, a measurable centered lift, the zero first moment of its seed, and the reflected parabolic-window lower bound, including its integration against a dominating measure on the circle. On the line they also prove that both endpoints of a maximizing seed have zero mass. A maximizing quadratic window can be tested at each displacement. The resulting quadratic inequality forces the first moment to vanish and avoids differentiating under the integral.
* `Harmonics`, `Bernstein`, and `Kernels` certify positivity of the five- and nineteen-degree kernels and of the three ordinary overlap polynomials. They verify the three overlap levels on the specified cosine band and bound a translated cosine integral by its Fourier modulus. `MassCaps` proves the quadratic mass cap, concentric mass cap, and crossing formula for the two affine inner bounds.

## Rectangle certificates

`Certificate/export.py` extracts the branch parameters, closed subdivision, and successful test from the supplied Python implementation. The generated inputs are included in `Certificate/LineData.lean` and `Certificate/DiameterData.lean` under the `DiffBases` module directory. The Lean build runs independently of the exporter and the original scripts. The two requested runs both supply zero for the separate pole charge.

`Certificate/Replay.lean` recomputes the directed integer tests for the selected witnesses. It recalculates the widths, arc caps, shell charges, repeated-convolution caps, and acceptance comparisons. `Certificate/Bounds.lean` proves the directions of integer multiplication, division, and square-root rounding. Its rectangle lemma locates an accepted leaf for a real candidate satisfying the initial seed-mass and variance bounds. The four branch-check modules verify every angular branch with kernel reduction. `Certificate/Results.lean` collects them, checks the encoded trial costs, radii, branch ordering, first-mode budgets, and positivity checks, and counts the trees.

| Case | Angular branches | Internal nodes | Accepted leaves | Empty clipped leaves | Nonempty nodes visited |
|---|---:|---:|---:|---:|---:|
| Unrestricted | 50 | 1,054 | 1,100 | 4 | 2,154 |
| Restricted | 50 | 2,997 | 3,047 | 0 | 6,044 |

The single-radius and probe rejection theorems apply these comparisons to the physical candidate and give a contradiction in each density case.

## Historical Phase 1 verification

The transcripts in this section record the project before the analytic bridge. The final Phase 2 gate outputs appear above.

The project pins Lean v4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. The commands below run in the track's `lean` directory. The source scan covers project-owned Lean files and excludes Lake's vendor and build directory.

### Toolchain and cache

`env MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache" /Users/user/.elan/bin/lake exe cache get` exited 0.

```text
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
No files to download
Already decompressed 8908 file(s)
```

### Arithmetic branch verification

`/Users/user/.elan/bin/lake build DiffBases.Certificate.LineChecks DiffBases.Certificate.DiameterChecks1 DiffBases.Certificate.DiameterChecks2 DiffBases.Certificate.DiameterChecks3` exited 0.

```text
✔ [2/8] Built DiffBases.Certificate.Replay (6.5s)
✔ [3/8] Built DiffBases.Certificate.LineData (8.3s)
✔ [4/8] Built DiffBases.Certificate.DiameterData (10s)
✔ [5/8] Built DiffBases.Certificate.LineChecks (622s)
✔ [6/8] Built DiffBases.Certificate.DiameterChecks1 (1242s)
✔ [7/8] Built DiffBases.Certificate.DiameterChecks2 (1411s)
✔ [8/8] Built DiffBases.Certificate.DiameterChecks3 (2088s)
Build completed successfully (8 jobs).
```

### Source scan

`project-owned *.lean scan` exited 0.

```text
29 project-owned Lean files scanned; 0 forbidden-token matches.
```

The scan checks the literal strings `sorry`, `admit`, `axiom `, `native_decide`, `implemented_by`, `unsafe`, `opaque `, `partial `, and `extern `.

### Default build

`/Users/user/.elan/bin/lake build` exited 0.

```text
✔ [3165/3168] Built DiffBases.Certificate.Results (95s)
✔ [3166/3168] Built DiffBases.Harmonics (119s)
✔ [3167/3168] Built DiffBases (130s)
Build completed successfully (3168 jobs).
```

### Phase 1 public interface

Phase 1 finished before the three headline declarations were introduced. The final public-interface check is transcribed above.

### Verified declarations and their dependencies

`/Users/user/.elan/bin/lake env lean VerifyProved.lean` exited 0.

```text
@DiffBases.difference_basis_lower_bound_upto : ∀ {n : ℕ} {A : Finset ℤ},
  1 ≤ n → n ≤ 78563 → DiffBases.Covers n A → 9737931 * ↑n < 4000000 * ↑A.card ^ 2
@DiffBases.restricted_ruler_lower_bound_upto : ∀ {n : ℕ} {A : Finset ℤ},
  1 ≤ n → n ≤ 5229 → DiffBases.Covers n A → 24347 * ↑n < 10000 * ↑A.card ^ 2
@DiffBases.autocorrelation_leech_upper_bound : ∀ {f : ℝ → ℝ},
  MeasureTheory.Integrable f MeasureTheory.volume →
    (∀ (x : ℝ), 0 ≤ f x) →
      ∫ (x : ℝ), f x = 1 →
        ∀ {m : ℝ},
          (∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc (-1) 1), m ≤ ∫ (x : ℝ), f x * f (x + t)) →
            m < 1000000000000 / 2434467256421
'DiffBases.finite_fourier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.finite_leech_sine' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.finite_leech_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.difference_basis_lower_bound_upto' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.restricted_ruler_lower_bound_upto' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.thickened_basis_with_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.basis_bound_of_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.restricted_bound_of_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.floor_ae_of_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.correlation_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.excess_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.excess_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.fourier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.autocorrelation_leech_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.density_angle_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.trialPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.trial_sinc_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.line_fourier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.diameter_fourier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.finite_line_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.line_pruning_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.line_pruned_spectral_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.density_difference_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.density_short_cost_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.spectral_test_of_density_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.exists_centered_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.maximum_window_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.seed_peak_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.maximum_window_barycenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.centered_window_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.circle_reflected_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.arc_mass_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.concentric_arc_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.inner_window_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.quintic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.translated_cos_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.r3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap1_majorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap2_majorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Poly.overlap3_majorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.mul_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.mulUp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.div_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.divUp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.sqrtUp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.Tree.locates' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.replay_locates_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiffBases.Certificate.line_cover_replay' depends on axioms: [propext]
'DiffBases.Certificate.diameter_cover_replay' depends on axioms: [propext]
'DiffBases.Certificate.line_metadata' does not depend on any axioms
'DiffBases.Certificate.diameter_metadata' does not depend on any axioms
'DiffBases.Certificate.line_guards' does not depend on any axioms
'DiffBases.Certificate.diameter_guards' does not depend on any axioms
'DiffBases.Certificate.line_tree_counts' depends on axioms: [propext]
'DiffBases.Certificate.diameter_tree_counts' depends on axioms: [propext]
```

Across these declarations the reported dependencies are `Classical.choice`, `Quot.sound`, `propext`.

### Compiled module replay

`/Users/user/.elan/bin/lake env leanchecker -v DiffBases` exited 0.

```text
replaying DiffBases
replaying DiffBases.DensityMeasure
replaying DiffBases.Thickening
replaying DiffBases.FiniteLeech
replaying DiffBases.ContinuousFourier
replaying DiffBases.SpectralPruning
replaying DiffBases.MassCaps
replaying DiffBases.Harmonics
replaying DiffBases.Pruning
replaying DiffBases.Kernels
replaying DiffBases.Branches
replaying DiffBases.Coverage
replaying DiffBases.TrialFrequency
replaying DiffBases.Window
replaying DiffBases.Empirical
replaying DiffBases.Bernstein
replaying DiffBases.Certificate.Bounds
replaying DiffBases.Certificate.LineData
replaying DiffBases.Certificate.Replay
replaying DiffBases.Certificate.LineChecks
replaying DiffBases.Certificate.DiameterData
replaying DiffBases.Certificate.DiameterChecks2
replaying DiffBases.Certificate.Results
replaying DiffBases.Certificate.DiameterChecks3
replaying DiffBases.Certificate.DiameterChecks1
replaying DiffBases.CircleWindow
replaying DiffBases.Reductions
```
