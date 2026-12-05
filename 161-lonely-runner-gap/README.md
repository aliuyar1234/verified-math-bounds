# An Explicit Universal Lonely Runner Gap of 2⁻¹¹⁷ and a Machine-Checked Proof in Lean 4

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Number Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852175`](https://doi.org/10.5281/zenodo.24852175) · **Web:** [https://aliuyar.dev/math/lonely-runner-universal-gap/](https://aliuyar.dev/math/lonely-runner-universal-gap/)

**Result:** g > 2⁻¹¹⁷ and 2n·ML − 1 > 1/(2¹¹⁷ − 1) unconditionally; sparse g > 0.066830 and 2n·ML − 1 > 0.19018 vs. < 2^(4 − 2⁴³) / 5/192 (Hu–Jing recipe, Oct 2026)

**Verification:** Machine-checked in Lean 4 — 119 `.lean` files (14,193 lines, Lean 4.34.0).

Establishes and fully machine-checks in Lean 4 an explicit unconditional Lonely Runner gap of 2⁻¹¹⁷ (improving the printed Hu–Jing parameter recipe below 2^(4 − 2⁴³) and cutting Round 2's exponent from 912 to 117) alongside a sparse-pair relative gap exceeding 0.19018.

## Reproduce

`cd 161-lonely-runner-gap && python3 -B verify_r3.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker LonelyRunner`)

## Scope & Provenance

Verified locally via Lean 4.34.0 lake build, standalone leanchecker replay over all 117 modules, and independent exact rational Python checker; awaiting independent peer review.
