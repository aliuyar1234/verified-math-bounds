# Unit-Distance Avoidance in Three-Space: A Density Bound and a Ten-Color Lower Bound

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI 10.5281/zenodo.25132596](https://doi.org/10.5281/zenodo.25132596) · [Lean source](lean/) · [Lean archive](https://zenodo.org/records/25132596/files/track175-theoremA-lean4.tar.gz) · [Author page](https://aliuyar.dev/math/chromatic-number-r3-at-least-10/) · [Independent AI audit](R2_REFEREE_AUDIT.md)

Two points in three-dimensional space must have different colors if they are exactly one unit apart. The paper gives two independent results.

**Theorem A — density.** A measurable set containing no such pair has upper Banach density bounded by **1241/10000 = 0.1241 < 1/8**. Even eight such sets can cover at most 99.28% in the limit. Thus m₁(ℝ³) ≤ 0.1241 and χₘ(ℝ³) ≥ 9. The Lean 4.35.0 kernel verifies this unconditional proof end to end. Two separate Python implementations verify the [spectral certificate](record.json) using exact arithmetic, including the continuous intervals and the infinite tails. See the [analytic reduction](DENSITY_PROOF.md) and [second calculation](AUDIT.md).

**Theorem B — nine-color obstruction.** Nine measurable independent classes cannot cover three-space even up to a set of volume zero. This gives **χₘ(ℝ³) ≥ 10**. The [transfer theorem of Koshelev, Kupavskii and Voronov](https://arxiv.org/abs/2610.18907) then gives **χ(ℝ³) ≥ 10** for arbitrary proper colorings. This geometric and topological argument is independent of Theorem A and has no Lean formalization. It leaves the precise chromatic number open and gives no explicit finite ten-chromatic graph.

## Verification and review

The [Lean proof of Theorem A](lean/Track175/TheoremA.lean) starts with [measurable subsets of Euclidean three-space](lean/Track175/Density.lean). It covers all 54,400 quarter-unit intervals, every larger frequency and every residual shell degree. The external kernel checker replayed all **426 modules (117,100 lines)**. The [audit](LEAN_STATUS.md) covers 4,222 declarations. Both conclusions depend exactly on `[propext, Classical.choice, Quot.sound]`.

~~~lean
theorem Track175.density_bound : Track175.m₁ ≤ 1241 / 10000
theorem Track175.coloring_bound : 9 ≤ Track175.χₘ
~~~

An independent adversarial AI audit reported **SOUND (NO ERRORS FOUND)** for each claim. Independent human peer review is pending. AI coding agents operated by Ali Uyar assisted with proof development, Lean formalization, computation, testing and exposition.

For Theorem B the exact Python checks cover finite enumerations, sign tables and inequalities. The measure theory, topology and geometry are written proofs. Start with [the proof guide](TEN_PROOF.md) and [the dense-open argument](OPEN_PROOF.md). The principal steps for external scrutiny are

- passing from measurable classes to [minimal supports](REGULARIZATION.md) using [single-coordinate traces](TRACE_PROOF.md)
- obtaining connected sets for every face **at one center**, including [cancellation with matching component records](COMPONENTS.md) and [the spatial enumeration](SPATIAL_LINKS.md)
- deriving a [crossing continuum](OPEN_ANCHOR.md) and preserving clearance in the [one-contact tilt](OCTA_PROOF.md).

The transfer uses the [planar rigidity theorem](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026). The [stage report](R2_REPORT.md) also discusses separate questions on spheres and finite graphs. Its local links and sphere table have been updated for distribution. The audit records hashes of the original review inputs.

## Reproduce

For **Theorem A**, use this checkout or extract the [v2 Lean archive](https://zenodo.org/records/25132596/files/track175-theoremA-lean4.tar.gz). From the directory containing `lean/` run

~~~sh
cd lean
shasum -a 256 -c sources.sha256
export LEAN_NUM_THREADS=3
lake exe cache get
lake build
lake env lean Verify.lean
lake env leanchecker -v Track175 Verify
~~~

The [source guide](lean/README.md) explains the optional generators. The proof builds from the included Lean files.

For **Python verification**, use this project directory or the original ZIP preserved on Zenodo. The ZIP includes the historical v1 paper and notes. The separate v2 PDF and Lean archive document the formalization. Use Python 3 with the standard library and assertions enabled. No optimizer, downloaded proofs or search data are needed.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I verify.py
python3 -I independent.py
python3 -I audit.py
python3 -I bispectrum_replay.py
python3 -I -B weight9_check.py
```

| Command | Expected result |
|---|---|
| `verify.py` | All finite checks pass. The final density check uses 16,526 matrices, 103,076 samples, 5,425 intervals and a tail from 17,179. The two link searches give 72 surfaces each. |
| `independent.py` | The final bound is 1241/10000 with 36,783 intervals and a tail from 12,261. |
| `audit.py` | The exact arrays agree. The 123 deliberate rejections are expected. |
| `bispectrum_replay.py` | Separate [sphere area estimate](BISPECTRUM.md) of 2463/10000. |
| `weight9_check.py` | Separate [nine-site estimate](NINE_SITES.md) with 135 triangle types, 33,247 boxes and 63,924 pieces. |

The last two results are ancillary. Neither is used to prove Theorem A or B. The [geometry note](GEOMETRY.md) covers the independent-set construction and the finite graph checks. The historical [strong certificate](strong.json) gives 279/2000. It is distinct from the final spatial certificate.

Build the paper with `tectonic PAPER.tex`. The manuscript and notes are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier code uses the [MIT license](LICENSE-CODE).

## SHA-256

[SHA256SUMS](SHA256SUMS) covers all other tracked files in this directory. The Lean archive is distributed separately on Zenodo.

| File | SHA-256 |
|---|---|
| [track175-theoremA-lean4.tar.gz](https://zenodo.org/records/25132596/files/track175-theoremA-lean4.tar.gz) | `840b6a8e9da32f9e8480841cee36d4f8a0feef52ace1107519def77cd2e333f9` |
| [PAPER.pdf](PAPER.pdf) | `6196c968187e0ac4101eb7600da89fa624cea0f11964e778009f746396f222ba` |
| [PAPER.tex](PAPER.tex) | `5af1df1928f98d60de440ae6df7082ee9a1964e8d571cf2db152e1d05716af15` |
| [record.json](record.json) | `7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb` |
| [strong.json](strong.json) | `d4d2b978adfc0a62abe378dbde6193abf8012c9d8ae30299ebbb54e51f08c531` |
| [sphere_triples.json](sphere_triples.json) | `980fda324f8e60a1ea617816abccab8a0ad3956684403ea82b814af3a9a754c9` |
| [weight9.json](weight9.json) | `5f23a37832a57ab1aeb54ce0e0e0a211c791ef5d7831cd2904e7a49c05f18253` |
