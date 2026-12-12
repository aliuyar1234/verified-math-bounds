# Rota's Basis Conjecture in Rank Five

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI 10.5281/zenodo.25110577](https://doi.org/10.5281/zenodo.25110577) · [Author page](https://aliuyar.dev/math/rota-basis-conjecture-rank-5/) · [Proof files](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/rota-rank5-v1)

Reorder the entries in five rows, each a basis of a rank-five matroid. One can always make each column a basis as well. The rows may repeat, different rows may contain parallel elements, and the matroid may have three-element circuits or no field representation.

If three rows contain bases of a common proper flat of positive rank, the proof splits along that flat. Otherwise it constructs four bases and repairs a fifth column by choosing two donors. The choice depends on all five columns. Arbitrary triples of columns need not admit such a repair.

The paper also characterizes placements of three rows that accept every pair of future bases in a fixed matroid. The field argument lets the first three bases be placed as they arrive, with the last two given together. Two projective points suffice to protect the placement in every rank-preserving extension, and the bound is sharp over infinite fields.

## Reproduce

Use Python 3.10 or later in a writable directory. From **this Git directory**, run the following compound command. It fetches the [release](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/rota-rank5-v1) and extracts the 24 compressed certificates, preserving the tracked checker and manifest.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/rota-rank5-v1/rota-basis-conjecture-rank-5-proofs-r2.tar.gz -o rota-basis-conjecture-rank-5-proofs-r2.tar.gz &&
printf '%s  %s\n' 6b632c6b5e954f3b6cdb7297e828ab4ec68694fa33c4ff92a822f61995d5155c rota-basis-conjecture-rank-5-proofs-r2.tar.gz | shasum -a 256 -c - &&
tar -xzf rota-basis-conjecture-rank-5-proofs-r2.tar.gz --exclude='*/SHA256SUMS' --exclude='*/check_ordered.cpp' &&
shasum -a 256 -c proofs_r2/SHA256SUMS &&
python3 -B verify_r2.py
```

Alternatively, download and extract the [complete Zenodo ZIP](https://zenodo.org/records/25110577/files/rota-basis-conjecture-rank-5-artifacts.zip?download=1). From the folder containing the verifier run the following offline command.

```sh
shasum -a 256 -c proofs_r2/SHA256SUMS && python3 -B verify_r2.py
```

The [driver](verify_r2.py) builds the [94-line C++17 checker](proofs_r2/check_ordered.cpp) in a temporary directory if a compiler is available. Use `python3 -B verify_r2.py --python` to force the independent standard-library reader. Neither reader requires a SAT solver. A successful replay ends with `PASS all checks, 24 proofs and 1,057,490 derived clauses`.

| Scope | Ordered LRAT certificates (RUP only) | Derived clauses |
|---|---:|---:|
| Two-row completion | 9 | 410,443 |
| Shared flats | 3 | 79,898 |
| Initial placement and first repairs | 2 | 40,103 |
| Final repairs | 5 | 480,175 |
| **Main theorem** | **19** | **1,010,619** |
| Supplementary results | 5 | 46,871 |
| **All checks** | **24** | **1,057,490** |

### Construction

Import `arrange(rows, rank)` from `verify_r2`. Supply five bases of hashable labels and a function giving the matroid rank of a tuple. Each output column is in original row order. The construction itself uses no proof files.

```python
from verify_r2 import arrange
rows = [tuple(range(5))] * 5
columns = arrange(rows, lambda entries: len(set(entries)))
assert all(set(column) == set(range(5)) for column in columns)
```

## Verification boundary

The [report](R2_REPORT.md) gives the reductions and stress tests, including 600 deliberately unfavorable starts. The certificates check the finite formulas. Their applicability to arbitrary matroids is a written argument. There is no Lean 4 formalization.

AI coding agents operated by Ali Uyar assisted with the proof, code, tests and paper. The [independent AI audit](R2_REFEREE_AUDIT.md) records backward resolution, fault injection and fuzz tests on 70 matroid inputs. Its verdict was **SOUND (NO ERRORS FOUND)**. Independent human peer review is pending. No claim of priority is made.

## SHA-256

The [manifest](proofs_r2/SHA256SUMS) lists the report, verifier, C++ reader and each compressed trace. Portable links changed the report digest. The code and compressed proofs are byte-identical to the audited files.

| File | SHA-256 |
|---|---|
| `PAPER.pdf` | `cea39ebee99adf96f94da978d57ee352ad9526d2b76ed47e88d3d10aa0b57cca` |
| `PAPER.tex` | `5020ebdbb45aecbf6fbdfba0b54c6e193037e21b234bcf42c2d27df9afafae36` |
| `R2_REPORT.md` | `44d20bc2cd2ed9ff814f2ad339927e9565d171dc2002da58bb1bae7dfaddebab` |
| `R2_REFEREE_AUDIT.md` | `b84ab3061f91e78778ebd75018de454c7535b718b76b0d2c0b96c3edd5c219f1` |
| `verify_r2.py` | `57442af443a993ffa332c0916deccf640a93330c0d1ed699937fc4bf62e3bb50` |
| `metadata.json` | `85eaccdd402f295ad88778cd715346efed5afe56b85e3254695f8fdf21f86323` |
| `proofs_r2/check_ordered.cpp` | `13f533efe72cbd3a0b653bbf3bfd64a0b641401263b4e5e79ace819432a3052b` |
| `proofs_r2/SHA256SUMS` | `f6f1783b1c4cba0acdc175b1ae6b85b2d3cb30fa9705318ff2bcce496af65fc8` |
| `rota-basis-conjecture-rank-5-proofs-r2.tar.gz` | `6b632c6b5e954f3b6cdb7297e828ab4ec68694fa33c4ff92a822f61995d5155c` |
