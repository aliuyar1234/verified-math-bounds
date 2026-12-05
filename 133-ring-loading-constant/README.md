# A Machine-Checked 5/4 Upper Bound for the Ring Loading Constant

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Combinatorics & Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852131`](https://doi.org/10.5281/zenodo.24852131) · **Web:** [https://aliuyar.dev/math/ring-loading-five-fourths/](https://aliuyar.dev/math/ring-loading-five-fourths/)

**Result:** C₉₅ ≤ 5/4 = 1.25 (prior published: 13/10 = 1.30)

**Verification:** Machine-checked in Lean 4 — 12 `.lean` files (1,257 lines, Lean 4.34.0).

Lowers the universal upper bound on the ring loading constant from Däubel's 13/10 = 1.30 to 5/4 = 1.25 via an analytic parity-chain proof, formalized completely in Lean 4 including the uncrossing reduction to cycle routing.

## Reproduce

`cd 133-ring-loading-constant && python3 -B r2_cert.py --audit && python3 -B r2_stress.py` (Lean: `cd lean && lake build && lake env lean RingLoading/Verify.lean && lake env leanchecker RingLoading`)

## Scope & Provenance

Verified locally via Lean 4 lake build, standalone leanchecker, and exact rational Python audit scripts; awaiting independent peer review.
