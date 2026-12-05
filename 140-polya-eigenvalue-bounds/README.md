# Universal Lower Bounds for Individual Dirichlet Eigenvalues from Signed Fourier Moments, Weighted Coordinate Identities, and Fourier Gram Matrices

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Analysis & PDEs · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852141`](https://doi.org/10.5281/zenodo.24852141) · **Web:** [https://aliuyar.dev/math/polya-dirichlet-eigenvalue-bounds/](https://aliuyar.dev/math/polya-dirichlet-eigenvalue-bounds/)

**Result:** c₂ ≥ 0.72532285, c₃ ≥ 0.78224749, c₄ ≥ 0.82205650 (vs Nov. 2026 Wang–Xie 0.681188, 0.748347, 0.792644)

**Verification:** Lean 4 + exact rational certificate — 478 `.lean` files (48,344 lines, Lean 4.34.0).

Establishes strictly stronger universal individual Dirichlet eigenvalue lower bounds across every dimension n ≥ 2, raising the certified planar Weyl coefficient from 0.681188 (Wang–Xie, Nov. 2026) and 2/3 (Speciel, Oct. 2026) to 0.72532285 and bracketing the degree-5 planar relaxation within 0.00058.

## Reproduce

`cd 140-polya-eigenvalue-bounds && python3 -B verify_r2.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Polya`)

## Scope & Provenance

Round 1 all-dimension and n = 2..10 theorems and all 1,227 Round 2 finite-program shell certificates verified locally in Lean 4 and exact rational Python; Round 2 PDE-to-program transfer verified analytically and via exact Python certificates; awaiting independent peer review.
