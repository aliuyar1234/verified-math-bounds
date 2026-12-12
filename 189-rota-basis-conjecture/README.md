# Rota's Basis Conjecture in Rank Five

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI 10.5281/zenodo.25128724](https://doi.org/10.5281/zenodo.25128724) · [Author page](https://aliuyar.dev/math/rota-basis-conjecture-rank-5/) · [Complete Lean source](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/rota-rank5-v2-lean4) · [Verification record](LEAN_STATUS.md)

Reorder the entries in five rows, each a basis of a rank-five matroid. One can always make each column a basis as well. The rows may repeat, different rows may contain parallel elements, and the matroid may have three-element circuits or no field representation.

**Lean 4.35.0 checks this theorem end to end.** The [final declaration](lean/Rota/RankFive.lean) has no extra hypotheses.

```lean
theorem Rota.rank_five (α : Type*) : Rota.Square 5 α
```

[Square](lean/Rota/Occurrence.lean) quantifies over Mathlib’s `Matroid α` of rank five and any five bases. Each row is a bijection from the column indices to the input basis. Every column has a basis as its range. The ground type may be infinite.

If three rows contain bases of a common proper flat of positive rank, the proof splits along that flat. Otherwise it constructs four bases and repairs a fifth column by choosing two donors. The choice depends on all five columns. Arbitrary triples of columns need not admit such a repair.

The paper also characterizes placements of three rows that accept every pair of future bases in a fixed matroid. The field argument lets the first three bases be placed as they arrive, with the last two given together. Two projective points suffice to protect the placement in every rank-preserving extension, and the bound is sharp over infinite fields.

## Reproduce

### Lean proof of Theorem 1.1

The [complete archive](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/rota-rank5-v2-lean4) contains all 144 modules (19,503 lines), including the generated certificates and rules. Git carries 91 modules, the generators, pinned dependencies and [audit logs](lean/audit). Use the archive for a build. It needs no SAT solver, Python or external proof files. Install elan and allow about 25 GiB for compiled files and dependencies, plus the toolchain and temporary space.

In a fresh directory, download the source and verify it before extraction. [Zenodo v2](https://zenodo.org/records/25128724) mirrors the same archive.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/rota-rank5-v2-lean4/rota-rank5-lean4-complete.tar.gz -o rota-rank5-lean4-complete.tar.gz &&
printf '%s  %s\n' 355c30ce23968125293b366d8b2d76e415869e0ea4badd64e25c2f91455ac378 rota-rank5-lean4-complete.tar.gz | shasum -a 256 -c - &&
tar -xzf rota-rank5-lean4-complete.tar.gz &&
cd rota-rank5-lean4-complete/lean &&
shasum -a 256 -c audit/sources.sha256 &&
export LEAN_NUM_THREADS=3 &&
lake exe cache get &&
lake build &&
lake env lean Verify.lean &&
lake env leanchecker -v Rota RotaGen Verify
```

[Verify.lean](lean/Verify.lean) checks the expanded statement and audits 1,348,689 declarations. The theorem depends exactly on `[propext, Classical.choice, Quot.sound]`. The [build notes](lean/README.md) explain optional regeneration. The [replay record](LEAN_STATUS.md) lists the kernel checks in batches.

### Standalone certificate replay

Use Python 3.10 or later in a writable directory. From **this Git directory**, run the following compound command. It fetches the [release](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/rota-rank5-v1) and extracts the 24 compressed certificates, preserving the tracked checker and manifest.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/rota-rank5-v1/rota-basis-conjecture-rank-5-proofs-r2.tar.gz -o rota-basis-conjecture-rank-5-proofs-r2.tar.gz &&
printf '%s  %s\n' 6b632c6b5e954f3b6cdb7297e828ab4ec68694fa33c4ff92a822f61995d5155c rota-basis-conjecture-rank-5-proofs-r2.tar.gz | shasum -a 256 -c - &&
tar -xzf rota-basis-conjecture-rank-5-proofs-r2.tar.gz --exclude='*/SHA256SUMS' --exclude='*/check_ordered.cpp' &&
shasum -a 256 -c proofs_r2/SHA256SUMS &&
python3 -B verify_r2.py
```

Alternatively, download and extract the [original artifacts ZIP retained in v2](https://zenodo.org/records/25128724/files/rota-basis-conjecture-rank-5-artifacts.zip?download=1). The PDF and metadata inside that ZIP are from v1. Use the separate v2 PDF for the updated paper. From the folder containing the verifier run the following offline command.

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

The [report](R2_REPORT.md) gives the reductions and stress tests, including 600 deliberately unfavorable starts. Lean derives the 1,430,962 cited clauses for the 19 main traces from the matroid hypotheses and checks 44,562,138 binary resolutions. Across all 24 traces the kernel checks 45,736,552 binary resolutions. The five auxiliary traces are checked only as Boolean refutations. The separate online and extension theorems over fields remain written arguments.

AI coding agents operated by Ali Uyar assisted with the proof, Lean formalization, code, tests and paper. The [independent AI audit](R2_REFEREE_AUDIT.md) records backward resolution, fault injection and fuzz tests on 70 matroid inputs. Its verdict was **SOUND (NO ERRORS FOUND)**. Independent human peer review is pending. No claim of priority is made.

## SHA-256

The [manifest](proofs_r2/SHA256SUMS) lists the report, verifier, C++ reader and each compressed trace. Portable links changed the report digest. The code and compressed proofs are byte-identical to the audited files.

| File | SHA-256 |
|---|---|
| `PAPER.pdf` | `8bce70e173e3e6bf569caf7c1e52f5ccef488533823479e515c3966a14dceb66` |
| `PAPER.tex` | `7064804b133e96ff8ac686ce186f851e02358523e1fa076acb28aaa0a643367f` |
| `R2_REPORT.md` | `44d20bc2cd2ed9ff814f2ad339927e9565d171dc2002da58bb1bae7dfaddebab` |
| `R2_REFEREE_AUDIT.md` | `b84ab3061f91e78778ebd75018de454c7535b718b76b0d2c0b96c3edd5c219f1` |
| `verify_r2.py` | `57442af443a993ffa332c0916deccf640a93330c0d1ed699937fc4bf62e3bb50` |
| `metadata.json` | `015a871325607354913e47bef3e6efad6e16db253ea6475eacbd6c0960061572` |
| `proofs_r2/check_ordered.cpp` | `13f533efe72cbd3a0b653bbf3bfd64a0b641401263b4e5e79ace819432a3052b` |
| `proofs_r2/SHA256SUMS` | `f6f1783b1c4cba0acdc175b1ae6b85b2d3cb30fa9705318ff2bcce496af65fc8` |
| `rota-basis-conjecture-rank-5-proofs-r2.tar.gz` | `6b632c6b5e954f3b6cdb7297e828ab4ec68694fa33c4ff92a822f61995d5155c` |
| `rota-rank5-lean4-complete.tar.gz` | `355c30ce23968125293b366d8b2d76e415869e0ea4badd64e25c2f91455ac378` |
| `rota-basis-conjecture-rank-5-artifacts.zip` (original) | `0d20b925baccd9b9e56097ec200317afb6b66dc443c279b95af562bb6e912268` |
