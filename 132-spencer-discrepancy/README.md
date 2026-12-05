# A Lean-Checked Uniform Discrepancy Bound of 2.833771√n for Square Real Matrices

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Combinatorics & Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852127`](https://doi.org/10.5281/zenodo.24852127) · **Web:** [https://aliuyar.dev/math/spencer-discrepancy-2833771/](https://aliuyar.dev/math/spencer-discrepancy-2833771/)

**Result:** ‖Ae‖∞ ≤ 2.833771√n all n (2.833183√n + 0.213) vs 5.32 Spencer / 5.199 Belshaw / 4.1 Pesenti–Vladu / 3.65* Schmidt

**Verification:** Machine-checked in Lean 4 — 336 `.lean` files (40,092 lines, Lean 4.34.0).

Proves and fully machine-checks in Lean 4 a uniform discrepancy bound of 2.833771√n for every square real matrix A ∈ [−1, 1]^(n×n) (leading coefficient 2.833183 with additive 0.213), cutting well below Spencer (5.32), Belshaw (5.199), Pesenti–Vladu (4.1), and Schmidt's unpublished 3.65.

## Reproduce

`cd 132-spencer-discrepancy && python3 -B r2_cert.py` (Lean: `cd lean && lake build && lake env lean SpencerDiscrepancy/Verify.lean && lake env leanchecker SpencerDiscrepancy`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker full-prefix replay and independent exact rational Python checker; awaiting independent peer review.
