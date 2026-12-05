# Formal Counterexamples to Proof Steps in Acyclic Edge Coloring and a Codegree-Dependent List-Coloring Bound

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852121`](https://doi.org/10.5281/zenodo.24852121) · **Web:** [https://aliuyar.dev/math/acyclic-edge-coloring-counterexamples/](https://aliuyar.dev/math/acyclic-edge-coloring-counterexamples/)

**Result:** 4 Lean-checked proof counterexamples; χ′ₐ(G) ≤ ⌈(1481/420)(Δ−1)⌉ for 5m ≤ Δ−1 (4(Δ−1) general)

**Verification:** Machine-checked in Lean 4 — 29 `.lean` files (2,613 lines, Lean 4.34.0).

Machine-checks four explicit finite obstructions to key resampling proof steps across KLS v1, FLM v1, and GKPT v9, alongside a universal Lean-checked codegree-dependent acyclic list-coloring theorem.

## Reproduce

`cd 130-acyclic-chromatic-index && python3 -B r1_cert.py && python3 -B r2_cert.py` (Lean: `cd lean && lake build && lake env lean AcyclicIndex/Verify.lean && lake env leanchecker AcyclicIndex`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker and exact rational Python checkers; awaiting independent peer review.
