# A Machine-Checked Sub-Five Covering Exponent for Marton's Conjecture over 𝔽₂ⁿ in Lean 4

**Author:** Ali Uyar ([aliuyar.dev](https://aliuyar.dev/)) · **Domain:** Additive Combinatorics · **Date:** 2026-12-05
**Paper:** [`PAPER.pdf`](./PAPER.pdf) · **DOI (v2):** [`10.5281/zenodo.24866019`](https://doi.org/10.5281/zenodo.24866019) (Concept DOI: [`10.5281/zenodo.24852122`](https://doi.org/10.5281/zenodo.24852122)) · **Web:** [https://aliuyar.dev/math/marton-pfr-exponent-below-5/](https://aliuyar.dev/math/marton-pfr-exponent-below-5/)

**Result:** Covering `C₁₈ ≤ 312380397/62500000 = 4.998086352 < 5` (`MartonPFR.marton_covering_below_five`, `MartonPFR.marton_covering_strict_exponent`) and universal KL `c_KL ≤ 249880397/62500000 = 3.998086352 < 4` (`MartonPFR.marton_kl_below_four`) unconditionally end-to-end in Lean 4 (vs. 5.2868 Song–Yue, 9 Liao, 12 GGMT); companion `c_ent < 5.2156652` and `c_sym < 2.4347052` certified in exact rational arithmetic via `r5_cert.py`.

**Verification:** Machine-checked in Lean 4 — 1,562 `.lean` files (282,394 lines, Lean 4.34.0 + Mathlib v4.34.0; 62,024 audited declarations; 133 retained certificate matrices / 43,741 positive-weight rows; `leanchecker` exit 0 over all 1,562 modules; standard axioms `[propext, Classical.choice, Quot.sound]` only; full log in [`LEAN_AUDIT.md`](./LEAN_AUDIT.md)), paired with the standalone exact rational checker `r5_cert.py` covering all 182 identities (including the remaining 49 identities for `c_ent` and `c_sym` outside Lean).

Formalizes and machine-checks unconditionally end-to-end in Lean 4 the sub-five Marton covering bound `C₁₈ ≤ 312380397/62500000 = 4.998086352 < 5` and universal KL bound `c_KL ≤ 249880397/62500000 = 3.998086352 < 4` over `𝔽₂ⁿ`, alongside exact rational certificates outside Lean for the companion entropic PFR constants `c_ent < 5.2156652` and `c_sym < 2.4347052`.

## Reproduce

**Lean 4 end-to-end proof (covering `< 5` and universal KL `< 4`):**

```sh
cd 131-marton-pfr-exponent/lean
lake build
lake env lean Verify.lean
lake env leanchecker -v MartonPFR Verify
```

**Exact rational certificate (all 182 identities, including companion `c_ent` and `c_sym`):**

```sh
cd 131-marton-pfr-exponent
python3 -IBS r5_cert.py
python3 -IBS r5_cert.py --fractions
```

## Scope & Provenance

Sub-five covering (`C₁₈ ≤ 4.998086352 < 5`) and universal KL (`c_KL ≤ 3.998086352 < 4`) bounds are proved unconditionally end-to-end locally in Lean 4.34.0 + Mathlib v4.34.0 (`lake build`, `Verify.lean`, and standalone `leanchecker` replay across all 1,562 modules, exit 0, strictly `[propext, Classical.choice, Quot.sound]`). The companion entropic PFR constants (`c_ent < 5.2156652` and `c_sym < 2.4347052`, from the remaining 49 of 182 identities in `r5_weights.json`) remain outside Lean 4 and are certified in exact integer/rational arithmetic via `r5_cert.py` and stress-tested by `r5_stress.py`. Awaiting independent peer review.
