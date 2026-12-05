# Domination Number Bounds for Graphs of Minimum Degree Four, Five, and Six: Lean-Checked Residual Potential Proofs

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852163`](https://doi.org/10.5281/zenodo.24852163) · **Web:** [https://aliuyar.dev/math/domination-min-degree-4-5-6/](https://aliuyar.dev/math/domination-min-degree-4-5-6/)

**Result:** γ(G)/n ≤ 1019/3104 (δ ≥ 5, vs. 1/3), 121/400 (δ ≥ 6, vs. 127/418), and 133/369 (δ ≥ 4, vs. published 4/11; above announced 16/45)

**Verification:** Machine-checked in Lean 4 — 38 `.lean` files (4,653 lines, Lean 4.34.0).

Establishes zero-hypothesis Lean-checked universal domination bounds of 1019/3104 for δ ≥ 5 (improving 1/3) and 121/400 for δ ≥ 6 (improving 127/418), plus 133/369 for δ ≥ 4 and a 155-vertex Claim F counterexample.

## Reproduce

`cd 154-domination-min-degree && python3 -B verify_r1.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Domination`)

## Scope & Provenance

Verified locally via zero-hypothesis Lean 4 leanchecker and exact rational Python checker; awaiting independent peer review.
