# Crossing Lemmas for Independent Odd Crossings and Graphs without Short Cycles

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Graph Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852165`](https://doi.org/10.5281/zenodo.24852165) · **Web:** [https://aliuyar.dev/math/crossing-lemma-variants-odd-girth/](https://aliuyar.dev/math/crossing-lemma-variants-odd-girth/)

**Result:** D = 39.065 vs 60.75 for ocr₋ (55.510% gain); c_b ≥ 1000/15723 > 1/16; C₄-free D < 2.386

**Verification:** Lean 4 (explicit geometric inputs) + exact rational certificate — 40 `.lean` files (4,315 lines, Lean 4.34.0).

Lowers the independent odd-crossing denominator from 60.75 to 54 (at m ≥ 6n) and 39.065 (at m ≥ 100n), pushes the bipartite midrange crossing constant strictly above 1/16 (c_b ≥ 1000/15723), and proves an explicit finite-density C₄-free quartic bound with cubic denominator below 2.386 at m ≥ 100n.

## Reproduce

`cd 155-crossing-lemma-variants && python3 -B verify_r1.py` (Lean: `cd lean && lake build && lake env lean Verify.lean && lake env leanchecker CrossingVariants`)

## Scope & Provenance

Verified locally via Lean 4 leanchecker (under explicit geometric hypotheses) and exact rational Python checker; awaiting independent peer review.
