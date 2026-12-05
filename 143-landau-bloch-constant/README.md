# A Computer-Assisted Lower Bound Above 0.515 for the Locally Univalent Bloch and Landau Constants

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Analysis & PDEs · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852147`](https://doi.org/10.5281/zenodo.24852147) · **Web:** [https://aliuyar.dev/math/landau-bloch-constant-0515/](https://aliuyar.dev/math/landau-bloch-constant-0515/)

**Result:** L ≥ B∞ ≥ 0.51525934 (prior: 0.51003053)

**Verification:** Exact integer interval certificate + partial Lean 4 library — 25 `.lean` files (2,330 lines, Lean 4.34.0).

Raises the certified lower bound on the locally univalent Bloch constant B∞ and Landau's constant L from 0.51003053 to 0.51525934 via cubic Hermite band bounds, degree-100/80 Toeplitz moment witnesses, and a 14-stage turning-cost coupling across 33 radial bands.

## Reproduce

`cd 143-landau-bloch-constant && python3 -B verify_r2.py` (Lean library: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Bloch`)

## Scope & Provenance

Full numerical bound verified locally via standalone exact integer interval arithmetic (packed and scalar Python modes); 49 supporting analytic theorems verified via Lean 4 leanchecker with the full universal inverse-disk transfer still open in Lean; awaiting independent peer review.
