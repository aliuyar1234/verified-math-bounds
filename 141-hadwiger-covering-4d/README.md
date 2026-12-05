# Improved Hadwiger Covering and Illumination Bounds in Dimensions Four through Eight, with a Lean 4 Proof of H₄ ≤ 92

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Convex & Discrete Geometry · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852143`](https://doi.org/10.5281/zenodo.24852143) · **Web:** [https://aliuyar.dev/math/hadwiger-illumination-dimensions-4-to-8/](https://aliuyar.dev/math/hadwiger-illumination-dimensions-4-to-8/)

**Result:** H₄ ≤ 92 (vs 96); H₅ ≤ 403, H₆ ≤ 1,091, H₇ ≤ 2,760, H₈ ≤ 6,780; H₅ˢ ≤ 233, H₆ˢ ≤ 724, H₇ˢ ≤ 2,182, H₈ˢ ≤ 6,130

**Verification:** Lean 4 + exact rational certificate — 22 `.lean` files (1,970 lines, Lean 4.34.0).

Proves H₄ ≤ 92 in Lean 4 via an extreme maximum-determinant width frame and four-cap cube retreat, and establishes strictly stronger general and centrally symmetric illumination bounds across dimensions 5 through 8.

## Reproduce

`cd 141-hadwiger-covering-4d && python3 -B verify_r2.py` (Lean $H_4 \le 92$: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Hadwiger`)

## Scope & Provenance

H₄ ≤ 92 verified end-to-end locally in Lean 4 (leanchecker) and exact rational Python; dimensions 5–8 bounds verified analytically and via exact rational Python certificates; awaiting independent peer review.
