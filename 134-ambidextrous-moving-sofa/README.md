# An Unrestricted Machine-Checked Upper Bound of 413/250 = 1.652 for the Ambidextrous Moving Sofa Constant

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Convex & Discrete Geometry · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852133`](https://doi.org/10.5281/zenodo.24852133) · **Web:** [https://aliuyar.dev/math/ambidextrous-moving-sofa-1652/](https://aliuyar.dev/math/ambidextrous-moving-sofa-1652/)

**Result:** C₄₁b ≤ 413/250 = 1.652 unconditionally vs. 2.2195… (Baek), 2√2 − 1 ≈ 1.8284 (Patankar), 433/250 = 1.732 (Kirschenman), and 333/200 = 1.665 (Round 1); Romik lower bound 1.644955…

**Verification:** Machine-checked in Lean 4 — 605 `.lean` files (130,432 lines, Lean 4.34.0).

Proves and fully machine-checks in Lean 4 the unrestricted upper bound C₄₁b ≤ 413/250 = 1.652 for the ambidextrous moving sofa constant, closing 91.9% of the gap between the prior 1.732 upper bound and Romik's sofa (1.6449552…).

## Reproduce

`cd 134-ambidextrous-moving-sofa && python3 -B r2_cert.py && python3 -B r2_stress.py` (Lean: `cd lean && lake build AmbidextrousSofa.Verify && lake env leanchecker AmbidextrousSofa.Verify`)

## Scope & Provenance

Verified locally via Lean 4.34.0 lake build, standalone leanchecker replay over all 605 modules (26,002 first-party theorems), and independent exact integer Python certificate checker; awaiting independent peer review.
