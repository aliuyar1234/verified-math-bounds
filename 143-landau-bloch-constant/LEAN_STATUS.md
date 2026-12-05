# Track 143 Lean verification

**The universal inverse-disk bound is open in this Lean project.** The R2 report gives the rational value `67536072992928323810021 / 131072000000000000000000`. No value above `0.51003053` has yet been certified here for all locally univalent maps.

## Target statement

The following is the proposed conclusion for an explicit real rational `C`.

```lean
∀ f : ℂ → ℂ,
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
  deriv f 0 = 1 →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) →
  ∃ (w : ℂ) (g : ℂ → ℂ),
    DifferentiableOn ℂ g (Metric.ball w C) ∧
    Set.MapsTo g (Metric.ball w C) (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball w C, f (g z) = z
```

The paper proves a bound for an infimum of suprema. Its final normalization lets a scale approach one. Choosing an attained radius strictly below the normalized bound avoids needing a separate attainment theorem at the endpoint.

## Certificate size

The supplied certificate contains 444 leaves, 33 bands, and 512 sectors. Its 7,501,824 stored choices already select individual profiles. Each selected four-control profile is evaluated at eight corners before the image-bin and turning-stage reductions. A literal scalar implementation would evaluate 240,058,368 control values at this step alone. These counts describe the source algorithm. They are not kernel timings.

The file `Bloch/CenterData.lean` contains the 444 rows of eight integer-coordinate centers in leaf-ID order. `generate_centers.py` extracts them from the supplied data. Lean checks the literals in blocks of 16 rows. The checked upper bound on the squared integer norm is 736423132770, with coordinates in units of one ten-millionth. This check covers the moving centers only.

## Analytic modules

| Lean modules | What they prove |
|---|---|
| `Normalize`, `Transfer` | `transfer_normalized` starts with exactly the three hypotheses on an arbitrary map in the target statement. Given an inverse-disk theorem of radius `R` for all Bloch-normalized maps, it constructs an inverse disk for the original map at every `0 < C < R`. The proof maximizes on a compactly shrunken disk and undoes both disk and affine transformations. |
| `Logarithm`, `HalfPlane`, `Distortion`, `Baseline` | `exists_normalized_log` constructs one holomorphic logarithm of the derivative on the disk. Its linear coefficient vanishes. `liu_minda` proves the exponential distortion inequality for every direction of every Bloch-normalized locally univalent map. Harnack's inequality on the half-plane gives the distortion estimate. The density decreases, has the stated integral on each band, and its primitive tends to one-half. |
| `Moments`, `MomentRows`, `Coefficients`, `Tail` | `explicit_logarithmic_row` proves positive semidefiniteness for arbitrary finite complex weights, rotations and test radii using the Taylor coefficients of the original logarithm, with each scale and rotation factor explicit. A two-frequency test gives the coefficient inequality. `coefficient_cap_100` proves the bound 16 from the real analytic hypotheses at the exact radius 199/200. `logarithmic_tail` bounds all omitted Taylor coefficients at once, for any cutoff and any point strictly inside the reference radius. |
| `Hermite`, `BandPolynomial`, `BandIntegral` | Repeated Rolle gives the cubic Hermite remainder with constant 1/384 in the unit coordinate. For any finite tail in degrees four and higher with coefficients bounded by 16, `band_fourth_bound` bounds its fourth derivative by `384 * Δ^4 / (1-h)^5`. `exponential_band` integrates the exponential tangent with the arithmetic mean of the four Bernstein controls. |
| `Dual` | `dual_plane` converts any nonnegative combination of verified rows to a lower bound while retaining a selected set of slopes. `row_rounding` charges a coefficient enclosure's width against the coordinate cap. |
| `Passage`, `Excess`, `Turning` | `firstPassageBand` constructs the last lower-radius hit before the first upper-radius hit for an arbitrary continuous radius. `band_gain` handles backtracking in its excess integral. `compact_excess_length` adds contributions on disjoint crossing sets and retains the signed radial excess on a compact path. `chord_turning_bound` bounds the actual endpoint angle from the weighted excess of a differentiable complex path. `angular_turning_bound` proves the integrated squared-angle estimate assuming polar unit-speed kinematics and the stated weight and derivative conditions. |
| `SourceGrowth`, `SchwarzPick` | `source_growth` obtains the sharp radial log bound for the quotient of the map by its input. `schwarzPick_modulus` proves the one-step disk-map modulus estimate. The two successive Schwarz divisions and directional source-window table remain open. |
| `Centers`, `CenterData`, `Stages` | The numeric center bound extends to any convex combination of the eight centers on each leaf. `corner_projected_clearance` combines the projected inequalities with one common center. `clearance_of_stages` combines any finite list of conditional stages with a single path budget. |
| `Radial` | `inverseBranch_of_radialLifts` constructs a holomorphic inverse on a disk from continuous lifts of its individual straight segments. No continuity of the lifts in the endpoint is assumed. The proof uses local invertibility of the given holomorphic map. `projected_clearance_le_dist` is the geometric disk-inclusion estimate. |

## Direct numerical replays

These runs use ordinary signed integer arithmetic in Python. They recompute the trigonometric enclosures, source windows, radial estimates and moving-center clearances at the chosen resolution. For a coarse sector with index j and stride k = 512 / bins, the chosen profile comes from fine sector j·k + floor(k/2). Each bound is recomputed over the full coarse sector. The minimum over all 444 leaves was as follows.

| Bins | Conditional stages | Exact scalar clearance | Decimal |
|---:|---:|---|---:|
| 64 | 14 | `128721802814414531417981 / 262144000000000000000000` | 0.4910347092 |
| 128 | 14 | `130205564860369131871481 / 262144000000000000000000` | 0.4966948122 |
| 256 | 14 | `132936330538694847594353 / 262144000000000000000000` | 0.5071118566 |
| 512 | 0 | `6705819029383540444099 / 13107200000000000000000` | 0.5116133903 |

The last run clears 0.51003053 with the unconditional windows alone. It still requires the analytic source-window proof and a kernel replay for the numerical clearance.

An adaptive run used the first grid meeting a target of 0.51501 on each leaf, with the original 512-bin grid as the fallback. It chose 64 bins on 6 leaves, 128 on 27, 256 on 78, and 512 on 333. Its actual minimum in Python was **16876054912888559260279 / 32768000000000000000000**, or 0.515016324245866676644256591796875. It retained 6,412,032 profile choices, 14.53% fewer than the original. This result measures one concrete coarsening policy.

Reproduce the two positive arithmetic targets from the `lean` directory. The adaptive mode compares signed scalar corner values and selects a grid independently for each leaf.

```sh
python3 -I -B compact_replay.py --bins 512 --stages 0 --workers 4
python3 -I -B compact_replay.py --adaptive --stages 14 --workers 5
```

## Remaining proof obligations

The analytic proof must identify the stored, rounded point and tapered moment rows with instances of the proved inequalities, derive the unconditional Schwarz–Pick and directional Taylor source windows, and prove that the coefficient cuts preserve every admissible map. The numeric checker must reconstruct the interval enclosures and validate the positive band estimates and clearance comparisons on the complete cover. The path argument must then show that every segment to the resulting shifted disk has a continuous lift, including escape at a finite maximal lift and the application of the band and turning inequalities to that lift. Until these steps are joined, the published rational remains a target.

## Axiom audit

The recursive source scan found zero forbidden tokens in 25 Lean files. `Verify.lean` audits all 49 public theorems. `Bloch.Centers.length_rows` uses no axioms, `Bloch.Centers.all_valid` uses only `propext`, and the other 47 report exactly `[propext, Classical.choice, Quot.sound]`.

## Verification timings

| Gate | Exit | Elapsed wall time |
|---|---:|---:|
| `lake build` | 0, zero warnings | 175.81 s |
| `lake env lean Verify.lean` | 0 | 68.00 s |
| `lake env leanchecker Bloch Verify` | 0 | 216.88 s |

The build used warm dependency and project caches. The kernel replay covered `Bloch`, its project submodules, and `Verify`. These timings apply to the supporting library described here. The universal inverse-disk theorem is still absent.

## Reproduction

The project pins Lean 4.34.0 and Mathlib v4.34.0, commit `5ed2965256430c3649e86755f9576b54eca72435`. Lake keeps its dependency checkouts and compiled proof objects in the track's `.lean-cache` directory. The supplied reference cache was copied using APFS clone-on-write. The cache command reported 8,908 files already decompressed.

```sh
cd /Users/user/Developer/math/143-landau-bloch-constant/lean
~/.elan/bin/lake exe cache get
rg --hidden --no-ignore -n -g '*.lean' '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' .
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
~/.elan/bin/lake env leanchecker Bloch Verify
```

The expected ripgrep exit code is 1 with empty output. To reproduce the numeric center literals from the archived R2 input, run `python3 -I -B generate_centers.py` in the same directory.
