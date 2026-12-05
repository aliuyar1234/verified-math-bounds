# Disproof of Haagerup's Conjecture on the Complex Grothendieck Constant: An Unconditional Lean 4 Proof and Two-Sided Exact Certificates

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Functional Analysis · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI (v2):** [`10.5281/zenodo.24869134`](https://doi.org/10.5281/zenodo.24869134) (concept DOI [`10.5281/zenodo.24852144`](https://doi.org/10.5281/zenodo.24852144)) · **Web:** [https://aliuyar.dev/math/haagerup-complex-grothendieck-disproof/](https://aliuyar.dev/math/haagerup-complex-grothendieck-disproof/)

**Result:** Unconditional Lean 4 disproof $K_G(\mathbb{C}) \le 140457/100000 = 1.404570 < \gamma_\dagger^{-1} = 1.40457593\ldots$, paired with the sharper exact-arithmetic two-sided enclosure $1.40095 < K_G(\mathbb{C}) < 1.404502384 < \gamma_\dagger^{-1}$ (prior: $1.40007 - 1.40489855$).

**Verification:**
- **Unconditionally machine-checked in Lean 4.34.0 + Mathlib v4.34.0 (`Grothendieck.haagerup_conjecture_disproof`, zero extra hypotheses):** `1,361` `.lean` files (`30,562` lines, plus `5` kernel-checked binary column tables in `certificates/`, `19 MB` total), `369,448` audited declarations under `Grothendieck`, zero forbidden tokens, `lake build` zero warnings (`5,132` jobs), `lake env leanchecker -v Grothendieck Verify` exit `0` replaying all `1,361` modules (`2 h 57 min 15.3 s`), axioms strictly `[propext, Classical.choice, Quot.sound]`. See [`LEAN_STATUS.md`](./LEAN_STATUS.md).
- **Exact integer and outward rational arithmetic (Python + C++17/GMP, outside Lean):** certifies the sharper two-sided enclosure `1.40095 < K_G(ℂ) < 1.404502384` (margin `> 7.355 × 10⁻⁵` below `γ†⁻¹`), compact upper witnesses (`< 1.4045650141` and `< 1.4045524011`), and length-`≤ 12` complex Hermite game ceilings (`< 1.404565`).

## Reproduce

- **Unconditional Lean 4 disproof:**
  ```sh
  cd 142-complex-grothendieck/lean
  lake build
  lake env lean Verify.lean
  lake env leanchecker -v Grothendieck Verify
  ```
- **Exact Python + C++17/GMP certificates:**
  ```sh
  cd 142-complex-grothendieck
  python3 -I -B verify_r3.py           # full two-sided 1.40095 < K_G(ℂ) < 1.404502384 + game ceilings
  python3 -B verify_short_witness.py   # 6-row compact witness (< 1.4045650141)
  python3 -B verify_harmonic_witness.py # 96-bin harmonic witness (< 1.4045524011)
  ```

## Scope & Provenance

Disproof `K_G(ℂ) ≤ 140457/100000 < γ†⁻¹` verified unconditionally end-to-end in Lean 4.34.0 + `leanchecker`; sharper two-sided enclosure `1.40095 < K_G(ℂ) < 1.404502384`, compact witnesses, and Hermite game ceilings verified locally in exact integer/rational Python + C++17/GMP checkers; awaiting independent peer review.
