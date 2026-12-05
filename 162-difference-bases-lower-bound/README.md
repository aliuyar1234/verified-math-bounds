# Improved Lower Bounds for Difference Bases, Restricted Rulers, and the First Autocorrelation Constant: A Machine-Checked Proof in Lean 4

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Additive Combinatorics · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852178`](https://doi.org/10.5281/zenodo.24852178) · **Web:** [https://aliuyar.dev/math/difference-bases-autocorrelation-constant/](https://aliuyar.dev/math/difference-bases-autocorrelation-constant/)

**Result:** |A|² > 2.43448275 n (d* ≥ 2.43448275), C₁c ≤ 4000000/9737931 ≈ 0.41076487, restricted |A|² > 2.43470 n vs. 2.43446726 (Leech 1956) and C₁c ≤ 0.410767175 (Sonny, Dec 2026)

**Verification:** Machine-checked in Lean 4 — 137 `.lean` files (13,794 lines, Lean 4.34.0).

Establishes and machine-checks in Lean 4 explicit unconditional bounds d* ≥ 2.43448275, C₁c ≤ 4000000/9737931 ≈ 0.41076487, and |A|² > 2.43470 n for restricted rulers, improving Leech (1956) by > 1.549 × 10⁻⁵ and Sonny (Dec 2026) by > 2.30 × 10⁻⁶ on C₁c while crossing the fixed-circle ceiling 2.434654377 in the restricted regime.

## Reproduce

`cd 162-difference-bases-lower-bound && python3 -B verify_r3.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker DiffBases`)

## Scope & Provenance

Verified locally via Lean 4.34.0 lake build, standalone leanchecker replay over all 135 modules, and independent exact rational Python checker; awaiting independent peer review.
