# Sub-Five Covering Exponent for Marton's Conjecture over 𝔽₂ⁿ via an Exact Rational Entropy Certificate

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Additive Combinatorics · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852123`](https://doi.org/10.5281/zenodo.24852123) · **Web:** [https://aliuyar.dev/math/marton-pfr-exponent-below-5/](https://aliuyar.dev/math/marton-pfr-exponent-below-5/)

**Result:** Covering C₁₈ < 4.9980864 (vs 5.2868 Song–Yue, 9 Liao, 12 GGMT); c_ent < 5.2157; c_sym < 2.4347

**Verification:** Exact rational certificate — None (pure exact-arithmetic certificate & written proofs).

Lowers the covering exponent for Marton's conjecture in 𝔽₂ⁿ below 5 to 4.9980864 (universal KL exponent 3.9980864) and sharpens the two-law and one-law entropic PFR constants to 5.2156652 and 2.4347052 via a self-contained exact rational certificate.

## Reproduce

`cd 131-marton-pfr-exponent && python3 -IBS r5_cert.py`

## Scope & Provenance

Verified locally via exact rational certificate checker (r5_cert.py) and numerical stress suite (r5_stress.py); not formalized in Lean 4; awaiting independent peer review.
