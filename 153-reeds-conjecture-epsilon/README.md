# A Universal Reed Colouring Coefficient of 41/250: Weighted List Pairing, Hermite Offer Bounds, and Six-Vertex Flag Certificates

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852161`](https://doi.org/10.5281/zenodo.24852161) · **Web:** [https://aliuyar.dev/math/reeds-conjecture-epsilon-0164/](https://aliuyar.dev/math/reeds-conjecture-epsilon-0164/)

**Result:** ε = 41/250 = 0.164 for large Δ (vs. 0.119 published by Hurley–de Joannis de Verclos–Kang 2022); sparse saving 0.218108 at s = 1/2

**Verification:** Lean 4 + exact rational certificate — 85 `.lean` files (14,557 lines, Lean 4.34.0).

Raises the asymptotic universal coefficient for Reed's conjecture from 0.119 to 41/250 = 0.164 using a weighted list-length pairing bound, Hermite-interpolated priority offers, and exact six-vertex flag certificates.

## Reproduce

`cd 153-reeds-conjecture-epsilon && python3 -B verify_r2.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker ReedConjecture`)

## Scope & Provenance

All finite certificates, matching lemmas, Hermite signs, and 31 interval witnesses verified locally in Lean 4 and Python; asymptotic graph-colouring transfer proved in R2_REPORT.md; awaiting independent peer review.
