# A Certified Two-Stage Cut for Lebesgue's Universal Covering Problem with Area Below 0.844087886357655

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Convex & Discrete Geometry · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852139`](https://doi.org/10.5281/zenodo.24852139) · **Web:** [https://aliuyar.dev/math/lebesgue-universal-cover-0844088/](https://aliuyar.dev/math/lebesgue-universal-cover-0844088/)

**Result:** Area < 0.844087886357655 (prior published: Gibbs 0.8440935944; net saving > 5.708 × 10⁻⁶)

**Verification:** Exact rational interval certificate — None (pure exact-arithmetic certificate & written proofs).

Improves Gibbs's 2018 upper bound (0.8440935944) for Lebesgue's universal covering problem to strictly below 0.844087886357655 (net saving > 5.708 × 10⁻⁶) via a two-stage bent-cut bootstrap and support-value bisection, while certifying a Reuleaux-pentagon obstruction against the symmetric 0.427 straight chord.

## Reproduce

`cd 137-lebesgue-universal-cover && python3 -IBS r3_cert.py && python3 -B r3_stress.py`

## Scope & Provenance

Verified locally via standalone exact integer/rational interval Python checker and independent floating-point stress suite; awaiting independent peer review.
