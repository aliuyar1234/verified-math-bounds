# Track 142 — Lean verification status

**The unconditional disproof is still open.** The rational target is `candidate = 140457 / 100000`. Lean now constructs the Taylor coefficients of a slightly contracted six-row kernel, proves their absolute convergence and identifies their sum with the physical kernel. One numerical inequality about those specific coefficients remains open.

The requested declaration in namespace `Grothendieck` remains a target.

```lean
theorem haagerup_conjecture_disproof :
    IsGrothendieckBound (candidate : ℝ) ∧
    complexGrothendieckConstant ≤ candidate ∧
    complexGrothendieckConstant < haagerupGamma⁻¹
```

## Current proof

The checked reduction has exactly one hypothesis.

```lean
theorem Grothendieck.Witness.comparison_of_contracted_gain
    (hpay : 1 ≤ (Grothendieck.candidate : ℝ) * Grothendieck.Witness.contractedGain) :
    Grothendieck.IsGrothendieckBound (Grothendieck.candidate : ℝ) ∧
    Grothendieck.complexGrothendieckConstant ≤ Grothendieck.candidate ∧
    Grothendieck.complexGrothendieckConstant < Grothendieck.haagerupGamma⁻¹
```

The contraction is `s = 999999 / 1000000`. Let `a[k]` be the Taylor coefficient of degree `2*k+1` of the six-row continuation, multiplied by `s^(2*k+1)`. The remaining claim is **`‖a[0]‖ − ∑ k≥1, ‖a[k]‖ ≥ 100000 / 140457`**. Both the sequence and its sum have fixed definitions in Lean. Applying the contraction to the old evaluator’s outward gain target would still leave an exact payment surplus of `25498030168934333 / 10000000000000000000000`. Proving that the evaluated numbers enclose the Taylor coefficients is the missing step.

- Lean proves rotation equivariance for the actual Gaussian kernel and the six-row mixture. It handles the exceptional zero observations by proving their probability is zero. [Gaussian rotation](lean/Grothendieck/Rounding.lean) · [Six-row continuation](lean/Grothendieck/Witness.lean)
- For real correlations in the open interval `(-1,1)`, Lean identifies the physical two-input rounding integral with the product of the two explicit Gaussian densities. It bounds the complex extension by the product of their absolute masses and proves analyticity wherever both covariance real parts are in that interval. [Density identity](lean/Grothendieck/RealLaw.lean) · [Analytic extension](lean/Grothendieck/KernelAnalytic.lean)
- Each row’s continuation agrees with its physical kernel on the real interval. The Taylor theorem on the open unit disk gives an absolutely summable odd series on the **closed** unit disk after contraction. Rotating the output makes the leading coefficient real and preserves every coefficient norm. [Odd Taylor series](lean/Grothendieck/OddTaylor.lean) · [Closed-disk transfer](lean/Grothendieck/WitnessSeries.lean)

## Compact finite-harmonic witness

A separate integer replay gives **1.4045524010304207**, with the final comparison against `140457 / 100000` made in rational arithmetic. This witness has five disk-valued finite-harmonic rows and twelve pure Gaussian helpers. It uses 96 nonuniform radial bins on each axis. The widest angular polynomial has modes from −48 through 48. Four phase rows use 610 Taylor coefficients and one uses 173. The helpers use the original 360-term evaluator.

Inside a radial cell, a stored dyadic Laurent polynomial `v` has modes −16 through 16. The sum of the absolute autocorrelation coefficients bounds `|v|²` by four. The response is `v(3−|v|²)/2`, multiplied by the phase of the conditioning coordinate, with the original signed-shift convention. It has modulus at most one by the identity `4−x(3−x)² = (4−x)(1−x)²` for `0 ≤ x ≤ 4`. The output is zero outside the radial square. The replay obtains the 97 Fourier coefficients by exact polynomial multiplication. Eight radial entries are checked independently by incomplete-gamma and Laguerre moment sums.

Run `python3 -B verify_harmonic_witness.py` from the track directory. It requires a C++17 compiler, GMP and `pkg-config`. The input coefficients and radial endpoints are frozen integers. The replay reports a combined absolute nonlinear prefix of `0.0000019978256537000307` and an error allowance of `0.000001848499315146103`. The Lean gain reduction above concerns the original six-row witness. The compact witness currently has a Python/C++ replay only. [Reproduction script](verify_harmonic_witness.py)

The suggested radius increase also faces a concrete obstruction for the existing preprocessing. At `t = 13/25 + (9/10)i`, one has `|t|² = 2701/2500 < 1.04²`, while the real part of `t(1−p−p t²)` for `p = 114/125` is `4179409/3906250 > 1`. The strip bound cannot certify the entire disk of radius 1.04 for these rows.

## Current verification

The commands below ran on 5 December 2026 in `142-complex-grothendieck/lean/` with Lean and Mathlib v4.34.0. The final build used the existing dependency cache and rebuilt the changed witness series and its dependents.

| Check | Wall time | Result |
|---|---:|---|
| Recursive forbidden-token scan including hidden, ignored and binary files | 0.057 s | Zero matches, `rg` exit 1 |
| `~/.elan/bin/lake build` | 341.551 s | Exit 0, zero warnings |
| `~/.elan/bin/lake env lean Verify.lean` | 157.485 s | Exit 0, all 49 declarations report exactly the three standard dependencies |
| `~/.elan/bin/lake env leanchecker -v Grothendieck Verify` | 270.157 s | Exit 0, replayed all 22 project modules including `Verify` |

The audit for the conditional comparison printed

```text
'Grothendieck.Witness.comparison_of_contracted_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The compact witness replay ran in 240.49 s from the track directory. [Integer replay output](.lean-cache/harmonic-release.log) · [Lean audit file](lean/Verify.lean) · [Dependency output](.lean-cache/contraction-check/verify.log) · [Kernel replay](.lean-cache/contraction-check/leanchecker.log) · [Build output](.lean-cache/contraction-check/build.log) · [Timings and exit codes](.lean-cache/contraction-check/status.json)

```sh
cd /Users/user/Developer/math/142-complex-grothendieck/lean
rg -a --hidden --no-ignore -l 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' .
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
~/.elan/bin/lake env leanchecker -v Grothendieck Verify
cd ..
python3 -B verify_harmonic_witness.py
```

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

The original evaluator uses Gaussian Hermite coefficients, radial Laguerre integrals and angular Fourier sums. The contracted route above proves existence, convergence and the physical series identity. Relating the evaluator’s finite coefficient enclosures and numerical tail bound to the Lean Taylor coefficients remains open. There is no declaration named `haagerup_conjecture_disproof` in the project.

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
