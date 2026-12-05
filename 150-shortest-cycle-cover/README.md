# Improved Bounds on Shortest Three-Cycle Covers for Bridgeless Multigraphs, Cubic Graphs, and Graphs of Minimum Degree Three

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852155`](https://doi.org/10.5281/zenodo.24852155) · **Web:** [https://aliuyar.dev/math/shortest-three-cycle-covers/](https://aliuyar.dev/math/shortest-three-cycle-covers/)

**Result:** δ≥3: 2347/1467m < 8/5m; cyc. 4-conn. cubic: 3877/2475m < 47/30m; general: 5m/3 − (log₂ m + 6)/13

**Verification:** Machine-checked in Lean 4 (parametric in published theorems) — 94 `.lean` files (11,241 lines, Lean 4.34.0).

Breaks 8/5 unconditionally for minimum-degree-three graphs (2347/1467m), improves Lukoťka's published 47/30 bound for cyclically 4-edge-connected cubic graphs to 3877/2475m, adds a −1/3 cubic offset, and improves the general logarithmic saving from (1/42) log₂ m to (1/12) log₂ m asymptotically—all formally verified in Lean 4 parametric in four published theorems.

## Reproduce

`cd 150-shortest-cycle-cover && python3 -B verify_r2.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker ShortestCycleCover`)

## Scope & Provenance

Verified locally via Lean 4.34.0 leanchecker (parametric in Edmonds, Jaeger, Lukoťka, and Song–Zhu) and exact rational Python fixture verifiers; awaiting independent peer review.
