# Unit-distance avoidance in three-space · Theorem A

Lean 4.35.0 and Mathlib v4.35.0 prove both bounds unconditionally. The kernel checks the full argument, including all 54,400 quarter-unit intervals and every residual shell degree.

~~~lean
theorem Track175.density_bound : Track175.m₁ ≤ 1241 / 10000
theorem Track175.coloring_bound : 9 ≤ Track175.χₘ
~~~

See [the definitions](Track175/Density.lean), [the final proof](Track175/TheoremA.lean), [the dependency audit](Verify.lean) and [the verification report](../LEAN_STATUS.md). Both conclusions depend exactly on `[propext, Classical.choice, Quot.sound]`. The 426 modules contain 117,100 lines. The independent kernel replay took about 66 minutes on the original machine.

## Reproduce

Install Lean via elan, then run these commands from this directory. The toolchain file and Lake manifest pin the dependencies. Allow space for Mathlib, its cache and the project build.

~~~sh
shasum -a 256 -c sources.sha256
export LEAN_NUM_THREADS=3
lake exe cache get
lake build
lake env lean Verify.lean
lake env leanchecker -v Track175 Verify
~~~

The build reads the included Lean sources directly. The optional Python scripts generate data or check provenance. Some overwrite generated files and should run only in a scratch copy. With the original Python verifiers and certificate in the parent directory, `python3 -I -B scripts/compare.py ..` compares the 28,433 signed coefficients.

[Version 2](https://doi.org/10.5281/zenodo.25132596) also contains the paper and the original Python archive. Theorem B, which gives ten colors, remains a written proof with exact Python checks for finite cases. It is outside this formalization. Independent human peer review is pending.

Ali Uyar · [ORCID](https://orcid.org/0009-0005-7490-8446) · [MIT license](../LICENSE-CODE)
