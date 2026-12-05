# Coupled Reciprocal Pairs, Trace-Field Discriminants, and Effective Dobrowolski–Lehmer Bounds

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Number Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852180`](https://doi.org/10.5281/zenodo.24852180) · **Web:** [https://aliuyar.dev/math/effective-dobrowolski-lehmer-bound/](https://aliuyar.dev/math/effective-dobrowolski-lehmer-bound/)

**Result:** log M(α) > 0.66012 B(d) & M > 1 + 0.66190 B(d) (Lean 4); log M(α) > 0.77622 B(d) & M > 1 + 0.77702 B(d) (3.10488× Voutier's 1/4, analytic + exact Python)

**Verification:** Lean 4 + exact rational certificate — 126 `.lean` files (22,964 lines, Lean 4.34.0).

Establishes an end-to-end Lean 4 machine-checked all-degree Dobrowolski–Lehmer bound of log M(P) > 0.66012 B(d) and M(P) > 1 + 0.66190 B(d) (2.64048× Voutier's 1/4), together with an unconditional Dedekind-zeta improvement to log M(α) > 0.77622 B(d) and M(α) > 1 + 0.77702 B(d) (3.10488× Voutier's 1/4) certified in exact Python arithmetic.

## Reproduce

`cd 163-dobrowolski-lehmer-constant && python3 -B verify_r2.py` (Lean elementary/spherical: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Dobrowolski`)

## Scope & Provenance

Elementary + spherical-packing bound (0.66012 / 0.66190) verified locally via Lean 4.34.0 lake build and standalone leanchecker replay over all 125 modules; unconditional Dedekind-zeta bound (0.77622 / 0.77702) proved analytically and verified locally via exact Python rational checker; awaiting independent peer review.
