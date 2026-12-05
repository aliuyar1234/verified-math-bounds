# Disproof of Haagerup's Conjecture on the Complex Grothendieck Constant: Two-Sided Exact Certificates and a Lean 4 Analytic Reduction

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Functional Analysis · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852145`](https://doi.org/10.5281/zenodo.24852145) · **Web:** [https://aliuyar.dev/math/haagerup-complex-grothendieck-disproof/](https://aliuyar.dev/math/haagerup-complex-grothendieck-disproof/)

**Result:** 1.40095 < KG(ℂ) < 1.404502384 < γ†⁻¹ = 1.40457593... (prior: 1.40007 – 1.40489855)

**Verification:** Lean 4 reduction + exact arithmetic certificate — 22 `.lean` files (2,565 lines, Lean 4.34.0).

Refutes Haagerup's 39-year-old conjecture on the exact value of the complex Grothendieck constant via cell-discretized two-coordinate unit-phase rounding with dual linear–cubic tensor preprocessing and a holomorphic Hardy-space tail bound, while tightening both sides to 1.40095 < KG(ℂ) < 1.404502384 and formalizing the complete analytic reduction in Lean 4.

## Reproduce

`cd 142-complex-grothendieck && python3 -B verify_short_witness.py && python3 -B verify_harmonic_witness.py` (full R3: `python3 -B verify_r3.py`; Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker -v Grothendieck Verify`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker (analytic reduction and Haagerup integral enclosure) and exact integer/rational Python+C++/GMP checkers (main two-sided bounds and compact witnesses); awaiting independent peer review.
