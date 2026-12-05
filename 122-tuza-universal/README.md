# A Universal Triangle-Cover Bound Below 27/10 for Tuza's Conjecture

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Combinatorics & Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852117`](https://doi.org/10.5281/zenodo.24852117) · **Web:** [https://aliuyar.dev/math/tuza-conjecture-below-27-10/](https://aliuyar.dev/math/tuza-conjecture-below-27-10/)

**Result:** τ(G)/ν(G) ≤ 2.69996123 (< 27/10) vs. 81/29 ≈ 2.79310345 (Hughes, Nov 2026)

**Verification:** Exact integer certificate + written graph proofs — None (pure exact-arithmetic certificate & written proofs).

Lowers the universal upper bound for Tuza's conjecture below 27/10 to 2.69996122..., improving the November 2026 benchmark of 81/29 by more than 0.093 via three-page residual reordering, preferred-spoke biased covers, and an exact all-blue clean-rich obstruction theorem.

## Reproduce

`cd 122-tuza-universal && python3 -B r5_certificates.py && python3 -B r5_obstructions.py && python3 -B r5_stress.py`

## Scope & Provenance

Exact integer Farkas certificate, finite obstruction proofs, and stress suites verified locally in standard-library Python; written graph-exchange proofs await independent peer review.
