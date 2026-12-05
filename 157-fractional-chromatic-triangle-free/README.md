# A Fractional Coloring Bound Below 7/2 for Triangle-Free Graphs of Maximum Degree Four

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852169`](https://doi.org/10.5281/zenodo.24852169) · **Web:** [https://aliuyar.dev/math/fractional-chromatic-triangle-free-deg4/](https://aliuyar.dev/math/fractional-chromatic-triangle-free-deg4/)

**Result:** χ_f ≤ 8018/2323 ≈ 3.4516 vs 7/2 (d = 4); 31899/8240 ≈ 3.8712 vs 4 (d = 5); girth ≥ 7: < 649/200 vs 17/5

**Verification:** Machine-checked in Lean 4 (zero hypotheses, bare SimpleGraph) — 32 `.lean` files (3,272 lines, Lean 4.34.0).

Breaks the 7/2 Molloy–Reed barrier for triangle-free graphs of maximum degree at most 4 by proving χ_f(G) ≤ 8018/2323 ≈ 3.4516 (narrowing the gap to C₁₃(1,5) at 3.25 by over 0.0484), with a zero-hypothesis pure-rational Lean 4 proof for all d = 4..16.

## Reproduce

`cd 157-fractional-chromatic-triangle-free && python3 -B verify_r1.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker FractionalChromatic`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker (zero hypotheses on bare SimpleGraph for d = 4..16 and C₁₃(1,5); exact polynomial integral certificate for girth ≥ 7) and exact rational Python checker; awaiting independent peer review.
