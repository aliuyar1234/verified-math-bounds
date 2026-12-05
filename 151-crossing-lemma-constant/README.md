# The Classical Crossing Lemma Below 1/27: Refined 5-Plane Density, Marked-Crossing Replay, and Random Edge Ordering

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852157`](https://doi.org/10.5281/zenodo.24852157) · **Web:** [https://aliuyar.dev/math/crossing-lemma-below-1-27/](https://aliuyar.dev/math/crossing-lemma-below-1-27/)

**Result:** cr(G) ≥ (1/26.98) m³/n² for m ≥ 7.369n and (1/26.41971) m³/n² for m ≥ 772n (vs. GD 2026 648/17689 > 1/27.3 for m ≥ 7.39n)

**Verification:** Lean 4 + exact rational certificate — 45 `.lean` files (3,672 lines, Lean 4.34.0).

Breaks the 1/27 barrier for the classical Crossing Lemma across both low (m ≥ 7.34n) and higher linear density regimes, improves the simple 5-plane edge cap from 7(n − 2) to 160(n − 2)/23, and proves PRTT Conjecture 5.7.

## Reproduce

`cd 151-crossing-lemma-constant && python3 -B verify_r2.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker CrossingLemma`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker (under explicit geometric drawing interfaces) and exact rational Python checkers; awaiting independent peer review.
