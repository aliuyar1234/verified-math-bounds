# A Rational Upper Bound of 3.91 for the Three-Dimensional Flatness Constant

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Convex & Discrete Geometry · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852137`](https://doi.org/10.5281/zenodo.24852137) · **Web:** [https://aliuyar.dev/math/flatness-constant-dim3-391/](https://aliuyar.dev/math/flatness-constant-dim3-391/)

**Result:** Flt(3) ≤ 391/100 = 3.91 (prior published: 1 + 2/√3 + ∛6 ≈ 3.97182 < 3.972)

**Verification:** Exact rational certificate — None (pure exact-arithmetic certificate & written proofs).

Lowers the three-dimensional lattice flatness upper bound from the Averkov-Codenotti-Macchia-Santos bound 1 + 2/√3 + ∛6 < 3.972 to 391/100 = 3.91 via coupled three-projection shadow enclosures and six-witness polar feasibility clipping.

## Reproduce

`cd 136-flatness-dim3 && python3 -IBS r3_cert.py && python3 -B r3_stress.py`

## Scope & Provenance

Verified locally via standalone exact integer/rational Python checker and independent exact stress suite; awaiting independent peer review.
