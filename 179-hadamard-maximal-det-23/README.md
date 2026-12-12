# Hadamard's Maximal Determinant Problem at Order 23: Exact Solution and Quantitative Stability for Orders 3 Modulo 4

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI 10.5281/zenodo.25122096](https://doi.org/10.5281/zenodo.25122096) · [Author page](https://aliuyar.dev/math/hadamard-maximal-determinant-order-23/) · [Candidate archive](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/hadamard-23-v1)

**g(23) = 2²² × 662,671,875 = 2,779,447,296,000,000.** The [2003 construction](https://arxiv.org/abs/math/0304410) attains the maximum. Equivalently the greatest absolute determinant at zero-one order 22 is 662,671,875. There are exactly 14 signed equivalence classes, or ten allowing transposition. The strongest prior normalized upper bound we found was [Yuta Kawakami’s 679,499,999](https://doi.org/10.5281/zenodo.24684642) of 30 November 2026, leaving 16,828,124. His bound is 668,499,999 if either normalized Gram contains −5. Neither estimate enters the proof.

For n ≡ 3 (mod 4) from 11 onward, either both parity-normalized Gram matrices attain the integral maximum Uₙ with seven equal parts, or 1 − (det X)²/Uₙ ≥ 363/(28n²). Equality at order 11 makes the coefficient sharp.

## Reproduce

The [Zenodo ZIP](https://zenodo.org/records/25122096/files/hadamard-maximal-determinant-order-23-artifacts.zip?download=1) is self-contained. In a Git checkout, enter this directory and fetch the one untracked input first.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/hadamard-23-v1/squares_r2.txt.gz -o squares_r2.txt.gz
```

The [same gzip file](https://zenodo.org/records/25122096/files/squares_r2.txt.gz?download=1) is on Zenodo. Use a writable directory, Python 3.11 or later with assertions enabled, C++20 with 128-bit integers, GMP headers and library, and Lean 4.34.0 for the auxiliary lemmas. Clang with address and undefined-behavior sanitizer support is needed for the sanitizer check. Python uses only its standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify_leaves_r2.py --workers 4
python3 -B verify_r2.py --quick --threads 4
python3 -B verify_more_r2.py
python3 -B sanitize_r2.py
lean -j1 CoreR2.lean
```

The first Python command verifies the complete stored list and all 14 positive controls. The quick search stops at a strict 680 million cutoff. The supplementary suite covers the repaired stability calculation. The sanitizer exercises smaller orders and selected controls. To reproduce the separate checker printed in the [AI audit](R2_REFEREE_AUDIT.md), use the following commands. Its driver uses eight streams.

```sh
clang++ -O3 -std=c++20 referee.cpp -o checkref
python3 -B replay.py
```

A fresh generation from scratch is optional and expensive. In a separate copy run `python3 -B verify_r2.py --threads 6`. Set `R2_KEEP_SQUARES=1` only if you want to replace the candidate file with regenerated output. Compare the uncompressed digest below. The [main transcript](verified_r2.log) records Python 3.14.9 and Apple Clang 21.0.0. The release controller builds with `-O3 -std=c++20 -pthread` and links GMP for the direct searches. The [manifest](SHA256SUMS) identifies the released sources. It cannot retroactively attest to the original executable.

| Individual-column exclusion | Candidates |
|---|---:|
| No possible column | 212,721 |
| Fewer than 23 columns, at least one | 127,329 |
| Inconsistent moments modulo 31 | 92,324 |
| Failed conditional span modulo 31 | 10 |
| Retained at equality | 1 |
| **Total** | **432,385** |

## Evidence and scope

The six-worker run including full inclusive generation took **8.93 hours** (32,164,723 ms overall, 28,031,085 ms in the generator). It produced 432,127 strict candidates and 258 ties. The independent AI audit verified all 432,385 stored candidates, regenerated all 7,983,464 size-19 prefixes and compared completions for 58,274 selected parents. It also tried targeted recovery for 388 graphs. One impossible graph required disabling the rank filter on the selected path. Neither the audit nor the publication checks repeated the full 8.93-hour enumeration. Completeness depends on the coverage argument and original execution.

The audit rated Theorem H **SOUND (NO ERRORS FOUND)** and the supplementary package **MINOR_FIXABLE_GAP**. The [report](R2_REPORT.md), paper §8.1 and [checker](stability_r2.py) now use m = lcm(1056, 32g). The periods are 176, 176, 264, 264, 264, 264 with zero admissible states. For g = 6, Y′ = 8X + 65Y preserves Y ≡ 6 (mod 8) from both seeds. The controller, reverse generator and alternate generator are the matching delivery versions. Files beginning with `verified` are historical transcripts, including the old residue periods. Files beginning with `release_` record fresh checks.

[CoreR2.lean](CoreR2.lean) checks only four cleared-denominator implications. The entire proof has no Lean formalization. AI coding agents operated by Ali Uyar assisted with proof development, implementation, testing and writing. Independent human peer review is pending.

| File | SHA-256 |
|---|---|
| PAPER.pdf | `4ea58ec38899f62b4bef4baf5553eb60caf6126906c1254bb922892b6646da8d` |
| squares_r2.txt.gz | `d5584bed8e70e73b1e7e9ea027cc7c071b033fdd24f989166f91f7e573f18070` |
| Decompressed candidate stream | `98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723` |

The manuscript and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [MIT license](LICENSE-CODE) covers the code.
