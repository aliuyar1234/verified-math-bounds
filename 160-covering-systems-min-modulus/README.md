# Every Distinct Covering System Has Minimum Modulus at Most 13,224

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Number Theory · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI:** [`10.5281/zenodo.24852171`](https://doi.org/10.5281/zenodo.24852171) · **Web:** [https://aliuyar.dev/math/covering-systems-minimum-modulus-13224/](https://aliuyar.dev/math/covering-systems-minimum-modulus-13224/)

**Result:** m₁ ≤ 13,224 vs. 13,278 (Dai–Li–Li–Yi Remark 1.4) and 13,999 (Theorem 1.3(i), Nov 2026)

**Verification:** Exact integer C++20 certificate (UBSan) — None (pure exact-arithmetic certificate & written proofs).

Lowers the general upper bound on the minimum modulus of a finite distinct covering system to 13,224 via a multi-tier backward joint saving program, conditional stopping at the 23-smooth boundary, a 300-million finite extension, and a certified cubic infinite tail.

## Reproduce

`cd 160-covering-systems-min-modulus && python3 -B verify_r4.py`

## Scope & Provenance

Verified locally via Clang C++20 directed-integer certificate with UBSan and unsigned-overflow traps plus exact CRT and rational oracle suites; awaiting independent peer review.
