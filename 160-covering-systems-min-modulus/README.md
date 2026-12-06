# Every Distinct Covering System Has Minimum Modulus at Most 13,224: An Unconditional Pure Lean 4 Proof

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Number Theory · **Date:** 2026-12-06
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI (v2.0):** [`10.5281/zenodo.24908412`](https://doi.org/10.5281/zenodo.24908412) (concept DOI [`10.5281/zenodo.24852170`](https://doi.org/10.5281/zenodo.24852170)) · **Web:** [https://aliuyar.dev/math/covering-systems-minimum-modulus-13224/](https://aliuyar.dev/math/covering-systems-minimum-modulus-13224/)

**Result:** Every finite distinct covering system of the integers has minimum modulus $m_1 \le 13{,}224$ (improving Dai–Li–Li–Yi Remark 1.4 $13{,}278$ by $54$ and Theorem 1.3(i) $13{,}999$ by $775$, Nov. 2026), proved unconditionally in pure core Lean 4.34.0 (`CoveringSystems.erdos_minimum_modulus_le_13224`).

**Verification:**
- **Unconditionally machine-checked in pure core Lean 4.34.0 (`CoveringSystems.erdos_minimum_modulus_le_13224`, zero external packages, zero Mathlib):** `12,392` `.lean` files (`2,539,703` lines, `854,708,028` bytes uncompressed; `234` top-level files tracked in git under [`lean/`](./lean), plus `12,158` generated certificate shard files in 3 deterministic `zstd -19` archives totaling `88.67 MB` on GitHub Release [`v2026.12-covering-13224-lean4`](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/v2026.12-covering-13224-lean4)), `1,117,546` audited declarations under `CoveringSystems`, zero forbidden tokens, warning-free `lake build` (`12,395` jobs), `lake env leanchecker -v CoveringSystems Verify` exit `0` replaying all `12,392` modules (`19,867.802 s` = `5 h 31 m 8 s`), axioms strictly `[propext, Classical.choice, Quot.sound]`. Certified backward saving root `382,273,010,586,113` clears the strict threshold `382,242,994,889,741` by `30,015,696,372` units of `2⁻⁵⁴`. See [`LEAN_AUDIT.md`](./LEAN_AUDIT.md).
- **Companion v1 directed-integer C++20 certificate (UBSan, preserved outside Lean):** certifies total bad mass `18,013,764,182,923,982 / 2⁵⁴ < 1` (margin `634,326,558,002 / 2⁵⁴`) using conditional stopping and a three-identity rough-prime tracker, compiled from source with `-fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all` together with all exact CRT and rational oracle suites.

## Reproduce

- **Unconditional pure Lean 4 proof:**
  ```sh
  cd 160-covering-systems-min-modulus/lean
  ./scripts/fetch_certificates.sh
  lake build
  lake env lean Verify.lean
  lake env leanchecker -v CoveringSystems Verify
  ```
- **Companion v1 C++20 directed-integer certificate:**
  ```sh
  cd 160-covering-systems-min-modulus
  python3 -B verify_r4.py
  ```

## Scope & Provenance

`CoveringSystems.erdos_minimum_modulus_le_13224` (`m ≤ 13,224`) is verified unconditionally end-to-end in pure core Lean 4.34.0 + `leanchecker` (zero Mathlib, standard axioms only); the companion v1 Clang C++20 directed-integer certificate (with UBSan and unsigned-overflow traps) and exact CRT/rational oracle suites are preserved locally for independent cross-checking; awaiting independent peer review.
