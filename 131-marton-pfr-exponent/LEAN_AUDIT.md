# Track 131 · Lean verification

For every nonempty finite set `A ⊆ 𝔽₂ⁿ`, let `K = |A + A| / |A|`. At most **2 K^4.998086352** translates of a single subgroup of size at most `|A|` cover `A`. Lean proves this unconditionally with covering exponent **312380397 / 62500000** and KL coefficient **249880397 / 62500000 = 3.998086352**. Each is below its respective threshold by exactly **119603 / 62500000 = 0.001913648**. [Theorems](lean/MartonPFR/Record.lean) · [Exact constants and strict inequalities](lean/MartonPFR/Terminal.lean)

## Exact theorem signatures

The KL theorem applies to every finite additive commutative group with a module structure over `ZMod 2`. For every probability law `P`, it supplies a subgroup `V` and an element `t` with positive coset mass such that `log |V| − entropy(P) − 2 log P(t + V) ≤ klExponent · ruzsaDistance(P,P)`. For the covering statements, `points H` is the finite set of elements of `H`, and `T` supplies the translations. [KL definition](lean/MartonPFR/Entropy.lean) · [Subgroup points](lean/MartonPFR/Covering.lean)

The declarations below use the notation and namespaces open in [Record.lean](lean/MartonPFR/Record.lean).

```lean
theorem MartonPFR.marton_kl_step9 {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] :
    KLSubgroupBound G Klstep9.R5.stage.result.value

theorem MartonPFR.marton_kl_below_four {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] :
    KLSubgroupBound G klExponent

theorem MartonPFR.marton_covering_below_five (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent

theorem MartonPFR.marton_covering_strict_exponent (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    coveringExponent < 5 ∧ ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent
```

## Verification on 2026-12-05

Lean 4.34.0 and Mathlib v4.34.0 at commit `5ed2965256430c3649e86755f9576b54eca72435`. Lake reused the saved compiled modules and completed 4,766 jobs with zero warnings. The verbose kernel replay covered all **1,562 project modules**, including `MartonPFR.Record`, `MartonPFR` and `Verify`. Its module list was compared by name with every project `.lean` file outside `.lake`. The replay used the pinned imported libraries. [Toolchain](lean/lean-toolchain) · [Dependency lock](lean/lake-manifest.json) · [Coverage and counts](lean/.lake/audit/round3-summary.json)

All four commands ran from `lean/`. Times were recorded with a monotonic clock. The build and signature check used `LEAN_NUM_THREADS=3`, and the independent replay used `LEAN_NUM_THREADS=2`.

| Command | Exit | Wall time (s) | Result |
|---|---:|---:|---|
| `ripgrep command below` | 1 | 0.055510583 | [Zero matches, empty output](lean/.lake/audit/round3-forbidden-scan.log) |
| `~/.elan/bin/lake build` | 0 | 41.154299917 | [Zero warnings](lean/.lake/audit/round3-build.log) |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 7.076017792 | [Types and dependencies checked](lean/.lake/audit/round3-verify.log) |
| `~/.elan/bin/lake env leanchecker -v MartonPFR Verify` | 0 | 7351.224249959 | [1,562 modules replayed](lean/.lake/audit/round3-leanchecker.log) |

The scan returned 1, the ripgrep exit code for zero matches. The full command arguments, start times and elapsed nanoseconds are in the [timing record](lean/.lake/audit/round3-times.json).

```sh
rg -a --hidden --no-ignore -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' . --glob '!{.lake/**}'
~/.elan/bin/lake build
~/.elan/bin/lake env lean Verify.lean
~/.elan/bin/lake env leanchecker -v MartonPFR Verify
```

### Axiom dependencies

The verifier checked the transitive axiom dependencies of **62,024** declarations in the `MartonPFR` namespace, including names with Lean’s private-name prefix. Every dependency set was a subset of the three allowed axioms. The verifier also type-checked the intended signatures and printed each of the three headline types and dependency lists. [Verifier](lean/Verify.lean) · [Lean output](lean/.lake/audit/round3-verify.log)

| Declaration | Axioms reported by Lean |
|---|---|
| `MartonPFR.marton_kl_step9` | `[propext, Classical.choice, Quot.sound]` |
| `MartonPFR.marton_kl_below_four` | `[propext, Classical.choice, Quot.sound]` |
| `MartonPFR.marton_covering_below_five` | `[propext, Classical.choice, Quot.sound]` |
| `MartonPFR.marton_covering_strict_exponent` | `[propext, Classical.choice, Quot.sound]` |

## Proof assembly

Each matrix combines positive-weight inequalities about finite probability laws. The arithmetic certificates check the coefficients, and the stage proofs connect the signed rows to their probability interpretations. The common bootstrap closes the 43 common cyclic bounds, and the second bootstrap closes the 57 KL cyclic bounds. The tightening chain first passes below four at `klstep9` and reaches the reported coefficient via `klstep28`. The uniform-law covering theorem then adds one to the KL coefficient. [Branch assembly](lean/MartonPFR/SymmetricStages.lean) · [Bootstrap closure](lean/MartonPFR/R5Bootstrap.lean) · [KL chain](lean/MartonPFR/R5KLChain.lean) · [Covering transfer](lean/MartonPFR/Marton.lean)

| Retained matrix family | Matrices | Positive-weight inequality rows |
|---|---:|---:|
| Outer diagonal | 1 | 253 |
| General bootstrap and refinement | 2 | 331 |
| Common cyclic | 43 | 15,087 |
| KL cyclic | 57 | 20,124 |
| Initial KL and 29 tightening steps | 30 | 7,946 |
| **Total** | **133** | **43,741** |

The counts omit the target row of each matrix. The catalogs contain 1,385 ordinary witnesses, 119 shared-label witnesses, and 387 KL witnesses. The 100 cyclic matrices reuse 4,395 specialized signed rows. The verifier checks the 133 matrix certificates and transposes, the 100 cyclic, 30 KL and three pair-stage applications, and the 4,348 coordinate and basis witnesses. [Ordinary rows](lean/MartonPFR/OrdinaryStage.lean) · [Shared-label rows](lean/MartonPFR/SharedStage.lean) · [KL rows](lean/MartonPFR/KLStage.lean) · [Specialized row comparisons](lean/MartonPFR/ResolvedCheck.lean) · [Verifier](lean/Verify.lean)

The final assembly equates each array of branch points with the corresponding list of certified points by projecting the proof-carrying entries. All 105 stage-result and assembly files reproduce byte for byte from the updated generator. [Generator](generate_lean_stage_results.py) · [Regeneration check](lean/.lake/audit/round3-regeneration.log)

## Project source sizes

Counts include the two root modules and every Lean file under `lean/MartonPFR/`. Each physical source line counts once. The figures exclude dependencies and build products.

| Source group | Files | Lines |
|---|---:|---:|
| Bridges | 7 | 228 |
| Certificates | 133 | 93,108 |
| CommonCatalogData | 337 | 23,458 |
| Conditioning | 19 | 960 |
| Core and project roots | 123 | 12,477 |
| Equivalences | 145 | 40,582 |
| KLCatalogData | 131 | 16,553 |
| KLSemantics | 94 | 11,659 |
| R5Results | 104 | 3,178 |
| ResolvedData | 185 | 21,358 |
| Rows | 133 | 45,869 |
| Shannon | 18 | 1,794 |
| SharedCatalogData | 133 | 11,170 |
| **Total** | **1,562** | **282,394** |
