# An Exact Rational Lower Bound of 0.380635951724713 for Erdős's Minimum Overlap Problem

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Additive Combinatorics · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852119`](https://doi.org/10.5281/zenodo.24852119) · **Web:** [https://aliuyar.dev/math/erdos-minimum-overlap-bound/](https://aliuyar.dev/math/erdos-minimum-overlap-bound/)

**Result:** μ ≥ 0.380635951724713 vs. 0.380635941855416 (Samar, Dec 2026) and 0.379005 (White, 2022)

**Verification:** Exact rational & integer certificate — None (pure exact-arithmetic certificate & written proofs).

Strengthens the binding central leaf of the 19-interval random-offset SDP certificate via a sharp moving-grid variance bound, exact integer spin-block margin extraction, and 24× multi-scale lag refinement to certify μ ≥ 0.380635951724713 in exact rational arithmetic.

## Reproduce

`cd 124-erdos-minimum-overlap && python3 -B r2_verify.py && python3 -B r2_joint.py`

## Scope & Provenance

Verified locally via standard-library Python exact rational/integer certificate checker and stress suite; awaiting independent peer review.
