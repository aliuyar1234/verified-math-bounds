# A Changing-Ellipse Sweep for Dudeney's No-Three-in-Line Problem

**Author** Ali Uyar (Vienna, Austria · [aliuyar.dev](https://aliuyar.dev/) · [github.com/aliuyar1234](https://github.com/aliuyar1234))
**Domain** Convex & Discrete Geometry · **Date** 2026-12-12
**Paper** [PDF](./PAPER.pdf) · [LaTeX](./PAPER.tex) · **DOI** `10.5281/zenodo.25109236` · [Web](https://aliuyar.dev/math/dudeney-no-three-in-line-156308/)

Let $D(n)$ be the largest number of points one can select on the $n\times n$ square grid with no three on a Euclidean line. The construction gives

$$
C_{98}=\liminf_{n\to\infty}\frac{D(n)}n\ge\frac{276992615}{177209344}=1.56308131810476\ldots.
$$

Thus $D(n)\ge\lceil1.56308\,n\rceil$ for every sufficiently large integer $n$. The proof gives no practical starting size or eventual ceiling at the rational endpoint. Hall–Jackson–Sudbery–Wild obtained $3/2$ in 1975. The gain over the unrefereed FYS2026 entry in [Tao’s catalogue, 98a](https://teorth.github.io/optimizationproblems/constants/98a.html) (8 December 2026, $1.551630293365$) is $0.0114510247\ldots$.

The [proof](./R2_PROOF.md) gives continuous and finite selection arguments (§§1–8 and Appendix A), the lattice and chord estimates (§§9–12), and a separate dual bound (Appendix B). The ceiling $78246850867/50000000000=1.56493701734$ applies only to the same clock, $52\times52$ partition and risk constraints at every pivot. The unrestricted value of $C_{98}$ remains open.

## Reproduce

From this writable directory, use Python 3.10+ and a C99 compiler available as `cc` with signed `__int128`. The [verifier](./verify_r2.py) embeds both certificates and compiles the integer loops in a temporary directory. Verification requires no external tables, network or numerical packages.

```sh
python3 -B verify_r2.py
R2_TRAP=1 R2_STRESS=1 R2_THREADS=1 python3 -B verify_r2.py  # Clang
/opt/homebrew/bin/tectonic PAPER.tex                        # rebuild the PDF on macOS
```

The staged default replay exited 0 in 108.27 s. It checked 80 rational rays, compared Python and C on 30 boxes and four dual rows, and rejected all seven negative controls. It tested 472,772 boxes and accepted 354,783 up to transposition, covering area 1. The final line is `PASS 276992615/177209344`.

The [independent adversarial AI audit](./REFEREE_AUDIT.md) records `ACCEPTED_NO_GAPS`. Its full serial Clang replay with undefined-behavior traps exited 0 in 21 min 57.83 s, checked 5,200 exact rational rays and rejected 7/7 negative controls. For that precise run use the inline dispatch driver under “Serial replay” in the audit. The second command above uses the normal one-worker executor. Both use C for the full cover. `R2_PURE=1` selects the much slower Python reference.

The [numerical search](./search_r2.py) is optional. It requires NumPy, SciPy and C++17. See the [report](./R2_REPORT.md) for search settings. Appendix C of the paper prints the input integers.

## SHA-256

| File | SHA-256 |
| --- | --- |
| `PAPER.pdf` | `a0dfabd7beef6a595da6494ddf48666f7e78e982955a2874beed73360ad9ceba` |
| `PAPER.tex` | `616838d51c08b9b48686b0ade4342da0d7bab7faa47241e6c7b65d7926d2b52d` |
| `R2_REPORT.md` | `f6564c61c1a137663fab9e90a44761e004c9e5e759469dfa7f95a7946a136d69` |
| `R2_PROOF.md` | `6e54ca1a102be1115e9f04e6d91a56dd4ca30ab038f8139901dc152353c6b983` |
| `REFEREE_AUDIT.md` | `14bc55926df7b3052429a83fc45887fa1825d05b8943c9a0bbef075de1ad3052` |
| `verify_r2.py` | `4cd17a6f93c318e1da9f44ec9c6f82802e68b3daad870d82043ff90850bd7b9d` |
| `search_r2.py` | `e15ed830971f970fa73d825322a72e87c04a17602ef684950a7e55fd01c5a1cd` |

## Scope & Provenance

The mathematical proof is written. Python and C99 check the finite inequalities in exact integer and rational arithmetic. There is no Lean formalization. Independent human peer review is pending.

The construction builds on agolkjaoi, DualverseAI and Thomas Prellberg. The search, proof, code, manuscript and separate adversarial audit were prepared with AI coding agents operated by Ali Uyar (December 2026).
