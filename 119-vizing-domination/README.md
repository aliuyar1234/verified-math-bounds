# A Universal 1397/2000 Domination Bound for Cartesian Products of Graphs

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852112`](https://doi.org/10.5281/zenodo.24852112) · **Web:** [https://aliuyar.dev/math/vizing-conjecture-domination-product/](https://aliuyar.dev/math/vizing-conjecture-domination-product/)

**Result:** γ(G □ H) ≥ (1397/2000) γ(G)γ(H) = 0.6985 γ(G)γ(H) (+191/6000 over Aliabadi–Krop 2/3), plus 7/10 conditionally

**Verification:** Exact rational certificate — None (pure exact-arithmetic certificate & written proofs).

Raises the universal lower bound for Vizing's conjecture from 2/3 to 1397/2000 = 0.6985 and establishes the 7/10 threshold whenever max(ρ(G)/γ(G), ρ(H)/γ(H)) ≥ 1/6 or min(ρ(G)/γ(G), ρ(H)/γ(H)) ≥ 3/20 via bin-universal incidence coupling, higher-rank Füredi covering slopes, local second moments, five-layer directional rectangles, dual Hou–Lu residual covers, and a multi-slice disjoint-copy reduction.

## Reproduce

`cd 119-vizing-domination && python3 -B r4_certificates.py && python3 -B r4_diagnostics.py && python3 -B r4_obstruction.py`

## Scope & Provenance

Exact rational Farkas certificate, conditional 7/10 coverage, diagnostics, and all three primal obstructions verified locally in Python without an LP solver; written graph-theoretic proofs await independent peer review.
