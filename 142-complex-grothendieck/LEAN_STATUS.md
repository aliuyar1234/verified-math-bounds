# Track 142 — Lean verification status

**The unconditional theorem passed Lean and independent kernel replay.** For every finite complex matrix, the vector objective is at most 1.404570 times its scalar phase bound. Consequently the complex Grothendieck constant is at most 1.404570, strictly below the reciprocal of Haagerup’s integral. [Final proof](lean/Grothendieck/Disproof.lean)

~~~lean
theorem Grothendieck.haagerup_conjecture_disproof :
    Grothendieck.IsGrothendieckBound (Grothendieck.candidate : ℝ) ∧
    Grothendieck.complexGrothendieckConstant ≤ Grothendieck.candidate ∧
    Grothendieck.complexGrothendieckConstant < Grothendieck.haagerupGamma⁻¹
~~~

The universal bound quantifies over all finite matrix sizes, vector dimensions and families of complex unit vectors. Its scalar bound quantifies over all unit complex phases on both sides. The constant is the supremum of the normalized vector objectives. The target is the rational number 140457/100000. Haagerup’s parameter is the integral of cos²(t)/√(1+sin²(t)) from zero to π/2. [Universal inequality and supremum](lean/Grothendieck/Transfer.lean) · [Candidate](lean/Grothendieck/Comparison.lean) · [Integral](lean/Grothendieck/Gamma.lean)

## Proof certificates

- All 12 helper rows fit both their signed and positive coefficient tables. [Helper reduction](lean/Grothendieck/HelperData/All.lean)
- All 50 radial modes are compiled and replayed. Their 4,800 columns check 2,815,104 cells. [Radial input](lean/Grothendieck/RadialData/AllModes.lean)
- All 485 angular banks check the Gaussian projections, 97 frequencies for each of five rows. Each row’s certified modes reconstruct its energy columns. The homogeneous polynomial calculation then checks all 2,613 retained coefficients, comprising four rows of 610 and one of 173. [Physical row 21](lean/Grothendieck/LayerData/Physical21.lean) · [Row 22](lean/Grothendieck/LayerData/Physical22.lean) · [Row 23](lean/Grothendieck/LayerData/Physical23.lean) · [Row 25](lean/Grothendieck/LayerData/Physical25.lean) · [Row 26](lean/Grothendieck/LayerData/Physical26.lean)
- The rational upper bound in the finite calculation rounds upward to 0.00001188430. The admissible value exceeds 0.00001205494. Their difference exceeds 0.00000017064. The analytic transfer converts this margin to the universal inequality. [Finite inequality](lean/Grothendieck/FrozenDebt.lean) · [Transfer](lean/Grothendieck/RoundedDebt.lean)

## Final verification

The commands below ran in the track’s `lean/` directory on 2026-12-05, using the release build of Lean v4.34.0 at commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b. The Mathlib checkout matched its manifest commit 5ed2965256430c3649e86755f9576b54eca72435 and had no tracked changes. Lake reused the certified shards in `.lean-cache/build`. The build timing covers that final incremental invocation. The replay checked every project module. It used `LEAN_NUM_THREADS=9`. [Machine-readable results](.lean-cache/round2-final/status.json)

~~~sh
rg -a --hidden --no-ignore -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' . --glob '!{.lake/**}'
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
~/.elan/bin/lake env leanchecker -v Grothendieck Verify
~~~

| Command | Exit | Wall time | Result |
|---|---:|---:|---|
| Source scan above | 1 | 0.017634583 s | [Zero matches](.lean-cache/round2-final/scan.log) |
| `~/.elan/bin/lake build` | 0 | 10.403500209 s | [5132 build jobs, zero warnings](.lean-cache/round2-final/build.log) |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 5.358388083 s | [Checked the theorem signature and all 369,448 namespace declarations](.lean-cache/round2-final/verify.log) |
| `~/.elan/bin/lake env leanchecker -v Grothendieck Verify` | 0 | 10635.301859625 s | [Replayed 1,361 modules](.lean-cache/round2-final/replay.log) |

The final theorem depends on exactly `[propext, Classical.choice, Quot.sound]`. The namespace audit includes private declarations and rejects any dependency outside those three. The project contains 1,361 Lean source files and 30,562 lines, including the umbrella module and verifier. The source module list and the replayed module list agree exactly. The saved source for the pre-existing BinaryLiteral pilot was restored to the package so its declarations are included in both checks. SHA-256 of `Verify.lean` is `6511dcedb303cb0c5fb26efb1c2560fa7e37bd25e209448945b32bc5138bc375`. [Audit implementation](lean/Verify.lean) · [Source and input checksums](.lean-cache/round2-final/sources.sha256)

## Arithmetic benchmark

The matched test checked the same 32 stored lines of row 26, frequency index 80, in each run. Each variant completed five times, with the run order rotated on the shared machine. Each line contains its full prefix. The table gives elapsed time for a fresh Lean process including imports. [All 20 exits and timings](.lean-cache/radial-pilot/round2-match-results.jsonl) · [Measurement script](.lean-cache/radial-pilot/round2_compare.py)

| Implementation and proof group | Median | Range |
|---|---:|---:|
| Recompute scales, 32 lines | 78.206 s | 64.047–84.940 s |
| Checked scales, 32 lines | 9.462 s | 8.455–11.144 s |
| Checked scales, 16 lines | 8.796 s | 7.773–10.662 s |
| Checked scales, 8 lines | 9.445 s | 7.220–12.113 s |

The checked scale table removes repeated integer logarithms of the same factorial ratios. The observed ranges overlap across the three group sizes, so the spectral modules retain 32-line groups. For row 26, frequency index 0, the full optimized bank built in 67.57 s including Lake and newly required dependencies. Replaying that bank alone took 79.07 s on the shared machine, with a reported peak resident size of 3,340,107,776 bytes. Each figure comes from one completed invocation. [Single-bank replay and memory measurement](.lean-cache/radial-pilot/round2-one-bank-replay.log) · [Scale identity](lean/Grothendieck/ScaleLines.lean) · [Full bank build](.lean-cache/radial-pilot/round2-scale-full.log) · [Targeted kernel replay](.lean-cache/radial-pilot/round2-scaled-replay.log)

## Earlier checkpoints

<details>
<summary>Verification history before the unconditional theorem</summary>

## What Lean proves for this witness

| Quantity | Checked result |
|---|---|
| Rounding rule | Five angular rules and twelve phase helpers, with exact rational weights. All 1,025 angular input polynomials pass their disk bounds. The measured kernel agrees with its analytic continuation on the real interval. [Witness](lean/Grothendieck/HarmonicWitness.lean) |
| Taylor coefficients | A finite Mehler identity expresses each coefficient as a sum of squared Gaussian projections. Each angular projection reduces to Gaussian moments on radial bins. Only one angular Fourier mode can contribute to a specified projection. [Spectral identity](lean/Grothendieck/KernelEnergies.lean) · [Radial reduction](lean/Grothendieck/BinnedMoments.lean) · [Rational interval theorem](lean/Grothendieck/CoefficientEnclosures.lean) |
| Leading coefficient | All 192 radial enclosures and 92,160 physical cell contributions are checked. The real part of the uncontracted leading coefficient lies in the displayed interval. [Radial intervals](lean/Grothendieck/LeadingBins.lean) · [Integer sums](lean/Grothendieck/LeadingDots.lean) · [Mixture bound](lean/Grothendieck/LeadingGain.lean) |
| Angular tails | For each strong row the sum from odd index 610 is at most `856 / 100000000`. For the mild row the sum from index 173 is at most `86 / 100000000`. These follow from certified supremum bounds of 115 and 32 on circles of radii 1.015 and 1.055. [Circle certificates](lean/Grothendieck/CircleCertificates.lean) · [Tail bounds](lean/Grothendieck/HarmonicTail.lean) |
| Pure helpers | The scalar phase coefficient at degree `2j+1` is π times the square of the central binomial ratio, divided by `4(j+1)`. The remaining absolute tail of each preprocessed helper is bounded by one minus its finite positive prefix. [Exact coefficients](lean/Grothendieck/PureSeries.lean) · [Helper tail](lean/Grothendieck/HelperTail.lean) |
| Final comparison | `Grothendieck.Harmonic.comparison_of_contracted_gain` gives all three requested conclusions assuming `1 ≤ (candidate : ℝ) * Harmonic.rounding.contractedGain`. The contraction is `999999 / 1000000`. [Closed-disk transfer](lean/Grothendieck/AnalyticRounding.lean) |

## Exact finite computation

`Harmonic.rationalDebt_correct` bounds all the required nonlinear terms by a rational expression in certified radial columns. The expression includes all 609 absolute values *after* mixing the 17 rows, each infinite tail allowance, and the total rounding charge `609 * 29 / 10^11`. The latter follows from `Harmonic.angularCenter_error`. The two rational endpoints used for π are `3.14159265358979323846` and `3.14159265358979323847`. [Rational expression](lean/Grothendieck/RationalDebt.lean) · [Per-coefficient error](lean/Grothendieck/AngularError.lean) · [Transfer from the finite inequality](lean/Grothendieck/FiniteGain.lean)

Each cell is computed from endpoint intervals for the Gaussian density and its primitive, followed by two Laguerre recurrences. The high-precision grid is `2^-2500`. The stored centers use `2^-112`. All 97 endpoint seed pairs have Lean certificates. Lean compiled all 117,120 radial cells at frequencies zero and one. The independent Python recurrence checked all 2,815,104 cells across 50 frequencies. The complete finite rational debt still requires a kernel-checked numerical evaluation. [Endpoint enclosures](lean/Grothendieck/EndpointSeeds.lean) · [Column validation](lean/Grothendieck/ColumnProposal.lean) · [Packed projection identity](lean/Grothendieck/AngularProduct.lean)

The complete independent reconstruction uses the following three commands. The first recomputes 2,815,104 real radial enclosures at the same precision as the Lean columns. The second uses signed 320-bit digits to evaluate all angular matrix products. The third applies the exact same angular rounding charge as the Lean inequality.

```sh
python3 -B verify_radial_grid.py .lean-cache/regenerated-112
python3 -B verify_angular_grid.py .lean-cache/regenerated-112
python3 -B verify_harmonic_witness.py --energy-dir .lean-cache/regenerated-112
```

```text
combined 1.4045696633484177 absolute prefix 1.9978256539396e-06 error 9.886470950374779e-06 strict comparison True
```

[Radial generator](verify_radial_grid.py) · [Packed angular products](verify_angular_grid.py) · [Lean identity for adding entire columns across all angular frequencies](lean/Grothendieck/CombinedColumns.lean) · [Lean modular polynomial evaluation](lean/Grothendieck/SpectralWitness.lean)

## Numerical replay

Run `python3 -B verify_harmonic_witness.py` from this directory. The original integer replay gives **1.4045524010304207**. The stricter command below uses the formally proved leading lower endpoint, the contraction, the uniform angular tail estimates and the positive-series helper tail formula. The finite prefix evaluations in this replay still run in Python and C++.

```sh
python3 -B verify_harmonic_witness.py --lean-tail-budgets
```

```text
combined 1.4045694608996024 absolute prefix 1.9978256537000307e-06 error 9.783851724733975e-06 strict comparison True
```

Both replays compare rationals before printing decimals. They require a C++17 compiler, GMP and `pkg-config`. The witness uses 96 radial bins per axis and angular modes −48 through 48. Four phase rows use 610 Taylor coefficients, one uses 173, and the twelve helpers use 360. [Reproduction script](verify_harmonic_witness.py)

## Verification of the harmonic leading coefficient

On 5 December 2026 the following commands ran in `142-complex-grothendieck/lean`. The build reused the local Mathlib and project cache. The preceding build of changed sources completed with zero warnings. There are 68 project Lean source files and 8,304 lines including the umbrella module and dependency audit.

| Command | Exit | Wall time | Output |
|---|---:|---:|---|
| `rg -a --hidden --no-ignore -l 'sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|partial\|ofReduceBool\|trustCompiler\|skipKernelTC' Grothendieck Grothendieck.lean Verify.lean` | 1 | 0.015 s | Empty |
| `~/.elan/bin/lake build` | 0 | 4.180 s | `Build completed successfully (3839 jobs).` Zero warnings |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 22.041 s | All 86 declarations report exactly `[propext, Classical.choice, Quot.sound]` |
| `~/.elan/bin/lake env leanchecker -v Grothendieck Verify` | 0 | 477.808 s | 68 modules replayed |

SHA-256 of `Verify.lean` is `9e79d97a5d85cebffc02e78085e300369fe6c202f0a325a661976dac22b7e269`. [Exact dependency output](.lean-cache/radial-pilot/leading-check/verify.log) · [Kernel replay](.lean-cache/radial-pilot/leading-check/leanchecker.log) · [Timings and exit codes](.lean-cache/radial-pilot/leading-check/status.json)

## Original six-row numerical witness

Run `python3 -B verify_short_witness.py` from the track directory. The script calls the original Round 3 integer evaluator. It constructs three cell rules and three pure Gaussian helpers. A 96-coefficient linear program selected the helpers from a pool containing signed two-term polynomials. The integer evaluator then recomputed the selected mixture with longer prefixes and rigorous tails. The cell rules are Round 3 phase rows 1, 2 and 3. Each pair of adjacent signed shifts is replaced by the floor of its arithmetic mean. This gives 384 shifts per row. The three preprocessing parameter pairs are (114/125, 3/250), (114/125, 3/250), and (3/40, 1/40). The third row reverses the second coordinate. The angular grid has 2,048 bins and the ratio grid has 1,024 intervals.

| Row | Rule | Integer weight |
|---|---|---:|
| 1 | Pure Gaussian with polynomial `P(s) = (-40817101057 s + 9182898943 s²)/50000000000` | 220340747 |
| 2 | First coarsened cell rule, 610 terms, radius 1.015 | 359653641740 |
| 3 | Second coarsened cell rule, 610 terms, radius 1.015 | 475797875439 |
| 4 | Third coarsened cell rule, 173 terms, radius 1.055 | 163940936912 |
| 5 | Pure Gaussian with `P(s) = 15/16 − s⁸/16` | 183232286 |
| 6 | Pure Gaussian with `P(s) = −3s/4 − s³/4` | 203972876 |

Divide the weights by their sum of 1,000,000,000,000. The helper rows use the Round 3 evaluator’s 360-term prefix. The exact replay reported the following.

```text
Independent incomplete-gamma and Laguerre cell checks 8
Enclosed radial Hermite tables through 610 terms
Unit phase row 610 analytic tail < 1.31985221027498e-06 linear 0.7129580089137598
Unit phase row 610 analytic tail < 1.31985221027498e-06 linear 0.7103635350381347
Unit phase row 173 analytic tail < 2.8964679081084e-07 linear 0.7164995292419384
Certified upper computation 1.4045650140599846 linear 0.7120059251020388 absolute nonlinear prefix 3.936351944543851e-05 total error 2.366269600111218e-06
Exact upper enclosure < 1.404570
```

The last comparison uses exact rational arithmetic. The three displayed outward rational targets give the gain 0.71196419531. Multiplying it by 1.404570 exceeds one by exactly 35498065667 / 10000000000000000. `Witness.numerical_margin` checks this arithmetic in Lean. Relating that gain to the actual six-row kernel remains the missing mathematical estimate. The preceding decimal values are printed for readability. A separate 27-row coarsening with a maximum of 540 phase terms passes `python3 -B verify_lean_witness.py` at **1.404559033**. A 96-term search over 146 columns gave an apparent 1.40456472 before including the tail. Including the available tail bounds and refitting gave 1.40562369. This experiment supplies no 96-term disproof.

For the six-row witness itself, the Round 3 Hardy estimate gives a weighted phase-tail allowance of 4.89276 at a 96-term cutoff. Using 610, 610 and 173 terms reduces that allowance to 0.00000115016. These are bounds from the evaluator. They explain why the same proof cannot simply discard the higher terms.

## Statements encoded in Lean

The package uses Lean `v4.34.0` and Mathlib `5ed2965256430c3649e86755f9576b54eca72435`. The library namespace is `Grothendieck`.

- `haagerupGamma` is the Mathlib interval integral of `Real.cos t ^ 2 / Real.sqrt (1 + Real.sin t ^ 2)` from zero to `Real.pi / 2`. `haagerupGamma_bounds` proves **0.71195865 < haagerupGamma < 0.71195869**. `haagerupGamma_pos` proves strict positivity. `haagerupConstant_bounds` proves **1.4045758 < haagerupGamma⁻¹ < 1.4045760**. The proof bounds a degree-24 polynomial by checking a squared residual identity and integrates the polynomial by the cosine-moment recurrence. [Integral proof](lean/Grothendieck/Gamma.lean)
- `IsGrothendieckBound C` quantifies over every finite complex matrix, every pair of families of unit vectors in `EuclideanSpace ℂ (Fin d)`, and every nonnegative scalar phase bound `S`. It asserts the vector objective is at most `C*S`. The vector entry is `inner ℂ (v j) (u i)`. The scalar entry is `a i * star (b j)`. `complexGrothendieckConstant` is the supremum of the vector objectives with scalar phase bound one. `constant_le_of_bound` proves any universal bound bounds this supremum. [Definitions and transfer](lean/Grothendieck/Transfer.lean)
- `kernel_transfer` takes a realizable kernel, a series identity on the closed unit disk, the absolute sum of the higher coefficients, and strict positivity of the gain. It proves `IsGrothendieckBound ((lead-tail)⁻¹)`. The proof uses actual tensor vectors and takes the supremum for a fixed matrix, whose sum of entry norms is a finite bound. It also covers phase bounds equal to zero. [Transfer proof](lean/Grothendieck/Transfer.lean)
- `halfGaussian_from_independent` constructs the Gaussian law from independent `ProbabilityTheory.gaussianReal 0 (1/2)` coordinates in any real orthonormal basis. `properGaussian_unitary` proves unitary invariance. `gaussianProjection_eq_of_gram` proves that every simultaneous projection law is determined by the complete Gram matrix. [Gaussian law](lean/Grothendieck/Gaussian.lean) · [Projection law](lean/Grothendieck/Projection.lean)
- `Gram.preprocess` realizes the linear–cubic preprocessing rule on unit vectors. `Gram.polynomial` realizes signed helper polynomials with an absolute coefficient budget of one. `gaussianRoundingKernel_valid` constructs a joint probability space with two independent Gaussian draws shared by every row and column. [Preprocessing](lean/Grothendieck/Preprocess.lean) · [Mixtures](lean/Grothendieck/Mixture.lean) · [Rounding](lean/Grothendieck/Rounding.lean)
- `diagonalDensity_mass` evaluates the four-real-dimensional integral of the absolute complex density in diagonal coordinates as **‖1 − x²‖ / (1 − (Re x)²)** for **|Re x| < 1**. `diagonalDensity_analytic` proves holomorphy on this strip after integrating against any measurable complex observable bounded by one. `hardy_tail_of_fourier` proves the geometric absolute-tail estimate from Parseval’s identity when the weighted coefficients are the boundary Fourier coefficients. `hardy_tail_of_circle_series` derives the same estimate from uniform convergence of the power series on that circle. [Density](lean/Grothendieck/Density.lean) · [Holomorphy](lean/Grothendieck/Holomorphic.lean) · [Tail](lean/Grothendieck/Tail.lean)

- `Cell.rule_norm` proves that every output of the integer cell rule has modulus one. `Cell.rule_measurable` proves measurability. `Cell.rule_charge` proves that rotating both inputs rotates the cell output whenever the conditioning coordinate is nonzero. `disk_series_of_radial` proves the passage from a real-axis series to the closed complex disk for a charge-one kernel. `Witness.sixRowKernel_valid` applies the realization theorem to the six explicit rows, with all weights and helper coefficient budgets checked in Lean. Reading the Lean literals back into Python matched every weight, all 1,152 signed shifts and all helper coefficients. A Python transcription of the Lean circle recurrence matched all 4,096 dyadic circle entries emitted by the Round 3 evaluator. [Integer cell rule](lean/Grothendieck/Cell.lean) · [Six-row kernel](lean/Grothendieck/Witness.lean)

The universal predicate has the following signature. `Vectors d` abbreviates `EuclideanSpace ℂ (Fin d)`.

```lean
def IsGrothendieckBound (C : ℝ) : Prop :=
  ∀ (m n d : ℕ) (M : Fin m → Fin n → ℂ) (u : Fin m → Vectors d) (v : Fin n → Vectors d),
    (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) → ∀ S : ℝ, 0 ≤ S → PhaseBound M S →
      ‖∑ i, ∑ j, M i j * inner ℂ (v j) (u i)‖ ≤ C*S
```

## Original uncontracted comparison

The concrete rational target is `candidate = 140457 / 100000`. Lean proves `(candidate : ℝ) < haagerupGamma⁻¹`. To deduce the disproof, the six-row kernel still needs a proved expansion on the closed unit disk and a verified lower bound on its gain. In the notation of `Witness.sixRow_comparison_of_coefficients`, the missing data and proofs are

```lean
lead tail : ℝ
c : ℕ → ℂ
hmass : HasSum (fun k => ‖c k‖) tail
hpay : 1 ≤ (candidate : ℝ) * (lead - tail)
hseries : ∀ z : ℂ, ‖z‖ ≤ 1 →
  HasSum (fun k => c k * grade (k+1) z)
    (Witness.sixRowKernel z - (lead : ℂ)*z)
```

The original evaluator uses Gaussian Hermite coefficients, radial Laguerre integrals and angular Fourier sums. The contracted route above proves existence, convergence and the physical series identity. Relating the evaluator’s finite coefficient enclosures and numerical tail bound to the Lean Taylor coefficients remains open. At this earlier checkpoint the project had no checked declaration named `haagerup_conjecture_disproof`.

## Earlier verification of the original 32 declarations

The following commands ran in `142-complex-grothendieck/lean/` against the earlier six-row source. The raw scan included hidden files, ignored files and binary contents.

| Command | Exit | Elapsed | Result |
|---|---:|---:|---|
| `rg -a --hidden --no-ignore -l 'sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern' .` | 1 | 0.125 s | Zero matches, empty output |
| `~/.elan/bin/lake build` | 0 | 725.617 s | Zero warnings. Final line was `Build completed successfully (3776 jobs).` |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 202.841 s | 32 declarations, each using exactly the three standard dependencies below |
| `~/.elan/bin/lake env leanchecker Grothendieck Verify` | 0 | 197.817 s | Empty output, successful kernel replay |

The build used cached Mathlib dependencies and recompiled changed project modules. Its measured wall time exceeded five minutes. These timings cover the partial formalization. The Python coefficient replay is separate.

[Scan output](.lean-cache/final/scan.log) · [Full build output](.lean-cache/final/build.log) · [Dependency output](.lean-cache/final/verify.log) · [Checker output](.lean-cache/final/leanchecker.log) · [Exit codes and timings](.lean-cache/final/status.json)

<details>
<summary>Exact dependency audit output</summary>

```text
'Grothendieck.haagerupGamma_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.haagerupGamma_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.haagerupConstant_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.PhaseBound.disks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.PhaseBound.expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Gram.grade' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.roundingKernel_of_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.kernel_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.constant_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.halfGaussian_from_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.properGaussian_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.complexGaussian_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.diagonalDensity_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.hardy_tail_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.shiftedPhase_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.shiftedPhase_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.gaussianProjection_eq_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Gram.preprocess' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.gaussianRoundingKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.diagonalDensity_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.candidate_lt_haagerup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.comparison_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Gram.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.RoundingKernel.mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Cell.rule_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Cell.rule_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Witness.sixRowKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Witness.sixRow_comparison_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.disk_series_of_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.hardy_tail_of_circle_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Cell.rule_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Grothendieck.Witness.numerical_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

</details>
