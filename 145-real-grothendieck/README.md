# Certified Two-Sided Bounds for the Real Grothendieck Constant: A Perturbed Degree-21 Hermite Game, Localized High-Order Tail Estimates, and an Independent Radial Rounding Scheme

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Functional Analysis · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852153`](https://doi.org/10.5281/zenodo.24852153) · **Web:** [https://aliuyar.dev/math/real-grothendieck-constant-bounds/](https://aliuyar.dev/math/real-grothendieck-constant-bounds/)

**Result:** 1.77321150 < KG(ℝ) < 1.77970615 (prior: 1.77300138 – 1.77987164)

**Verification:** Exact rational & Arb interval certificate — None (pure exact-arithmetic certificate & written proofs).

Narrows the certified interval for the real Grothendieck constant to (1.77321150574, 1.779706143292) via a perturbed degree-21 Hermite game with parity-sensitive Gaussian rearrangement and a C¹¹-localized 16th-order Cauchy tail bound, alongside an independent radial Laguerre scheme beating Krivine's bound.

## Reproduce

`cd 145-real-grothendieck && python3 -B verify_r1.py && python3 -B verify_r2.py --upper-only` (full lower replay uses pinned upstream HJM commit `7ab01d11`, omitted to avoid redistributing third-party code)

## Scope & Provenance

Verified locally via exact rational arithmetic, 384-bit outward Arb intervals, and checked integer flow/branching arithmetic (with full local upstream primitive rebuild); no Lean 4 proof; awaiting independent peer review.
