# Improved Transversal Bounds for Five- and Six-Uniform Hypergraphs and Total Domination

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Hypergraphs & Extremal · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852167`](https://doi.org/10.5281/zenodo.24852167) · **Web:** [https://aliuyar.dev/math/hypergraph-transversals-5-6-uniform/](https://aliuyar.dev/math/hypergraph-transversals-5-6-uniform/)

**Result:** τ/n ≤ 6983/18525 vs 2453/6500 (k=5); 56452/168777 vs 946/2821 (k=6); elementary 109/285 vs 17/44

**Verification:** Lean 4 (zero-hyp elementary; explicit deg-4 bases for records) — 63 `.lean` files (5,164 lines, Lean 4.34.0).

Improves the balanced 5-uniform transversal and δ ≥ 5 total domination constant from 2453/6500 to 6983/18525 (and gives a zero-hypothesis Lean-checked elementary bound 109/285 < 17/44), and improves the 6-uniform and δ ≥ 6 constant from 946/2821 to 56452/168777.

## Reproduce

`cd 156-hypergraph-transversal-5 && python3 -B verify_r1.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker HypergraphTransversal`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker (zero hypotheses for elementary 109/285; explicit published degree-4 base propositions for 6983/18525 and 56452/168777) and exact Python checker; awaiting independent peer review.
