# Universal Lower Bounds for Individual Eigenvalues of Clamped Poly-Laplacians and the Clamped Buckling Problem

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Analysis & PDEs · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852149`](https://doi.org/10.5281/zenodo.24852149) · **Web:** [https://aliuyar.dev/math/biharmonic-poly-laplacian-buckling-polya/](https://aliuyar.dev/math/biharmonic-poly-laplacian-buckling-polya/)

**Result:** Planar plate ≥ 0.760115 (vs 1/3 classical), order 3 ≥ 0.726058, order 4 ≥ 0.709818, buckling ≥ 0.910806 across n = 2..10

**Verification:** Lean 4 + exact rational certificate — 54 `.lean` files (11,879 lines, Lean 4.34.0).

Establishes an explicit universal all-order poly-Laplacian bound beating Levine–Protter for every n, l ≥ 2 and certifies 36 direct bounds across dimensions 2 through 10, raising the planar clamped-plate coefficient from 1/3 to 0.760115 and direct planar buckling to 0.910806.

## Reproduce

`cd 144-biharmonic-polya-bounds && python3 -B verify_r2.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Polya`)

## Scope & Provenance

Universal all-order occupation bound and exact planar plate (0.760115) and buckling (0.910806) moment-interface certificates verified locally in Lean 4 (leanchecker); full 36-record table, planar continuum ceiling, and arbitrary-domain PDE reduction verified analytically and via exact rational Python; awaiting independent peer review.
