# A Machine-Checked Lower Bound of 0.380635951724713 for Erdős's Minimum Overlap Problem in Lean 4

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Additive Combinatorics · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI (v2):** [`10.5281/zenodo.24864869`](https://doi.org/10.5281/zenodo.24864869) (Concept DOI: [`10.5281/zenodo.24852118`](https://doi.org/10.5281/zenodo.24852118)) · **Web:** [https://aliuyar.dev/math/erdos-minimum-overlap-bound/](https://aliuyar.dev/math/erdos-minimum-overlap-bound/)

**Result:** μ ≥ 380,635,951,724,713 / 10¹⁵ = 0.380635951724713 (both continuous `MinimumOverlap.continuous_lower_bound` and all-`N` discrete `MinimumOverlap.discrete_lower_bound`) vs. 0.380635941855416 (Samar, Dec 2026) and 0.379005 (White, 2022)

**Verification:** Machine-checked in Lean 4 — 760 `.lean` files (58,183 lines, Lean 4.34.0 + Mathlib v4.34.0; `leanchecker` exit 0 over all 760 modules; standard axioms `[propext, Classical.choice, Quot.sound]` only; full log in [`LEAN_AUDIT.md`](./LEAN_AUDIT.md)), corroborated independently by `r2_verify.py`.

Formalizes and machine-checks end-to-end in Lean 4 both the continuous lower bound `μ ≥ 380635951724713 / 10^15` and the exact zero-loss all-`N` discrete transfer (`discrete_nat_of_continuous`) for Erdős's minimum overlap problem: all 19 complete PSD matrices (dimensions 503, 363, 503, 403, 143, 103, 83, 63, and eleven 43×43), all 54,308 positive-product and odd-clique cut instances aggregated across 73 blocks, all 70 contiguous central-lag strips on the 24× refined grid, the sharp moving-grid variance bound & Bessel estimate, and kernel-checked boundary convention audits (`literal_lift_fails`, `four_cells_corrected_peak`).

## Reproduce

- **End-to-end Lean 4 proof & independent kernel replay:**
  ```sh
  cd 124-erdos-minimum-overlap/lean && lake build && lake env lean Verify.lean && lake env leanchecker -v MinimumOverlap Verify
  ```
- **Independent Python certificate replay & supplemental joint SDP ablations:**
  ```sh
  cd 124-erdos-minimum-overlap && python3 -B r2_verify.py && python3 -B r2_joint.py
  ```

## Scope & Provenance

Both headline theorems (`MinimumOverlap.continuous_lower_bound` and `MinimumOverlap.discrete_lower_bound` in [`lean/MinimumOverlap/Record.lean`](./lean/MinimumOverlap/Record.lean)) were verified locally via Lean 4.34.0 `lake build`, `Verify.lean` (SHA-256 `2a79f98d0529c176079aea8dcbaa9a8d7ad29207077148e71194304bd612b7f4`), standalone `leanchecker` replay across all 760 modules (exit 0), and independent standard-library Python certificate replay (`r2_verify.py`); supplemental joint SDP ablations (`r2_joint.py`) and stress tests (`r2_stress.py`) run in exact Python outside Lean. Awaiting independent peer review.
