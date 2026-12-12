# Track 184 — Lean verification

**All five propositions in [Challenge.lean](lean/Challenge.lean) are proved.** [Solution.lean](lean/Solution.lean) exports the results. [Verify.lean](lean/Verify.lean) checks their types against the unchanged challenge and audits their dependencies. The [complete source package](track184-lean-complete.zip) contains the 84 Lean files and three pinned project files under `lean/`.

## Public results

All names below are in `FEI.Results`. For product laws, Δ = D − V. All logarithms in the headline entropy constants are base two.

| Challenge | Theorem | Scope |
|---|---|---|
| `weightedProduct` | `weightedProduct` | H⁺ ≤ (35/4) Δ for every real weighted threshold and every product law, including deterministic coordinates |
| `weightedTree` | `weightedTree` | The same bound for arbitrary depth and fan-in with disjoint input blocks |
| `ordinaryFair` | `ordinaryFair` | H ≤ log₂(24 + 2e) I for a single fair threshold, with H < 4.88 I when I > 0 |
| `transfer` | `transfer` | For any Boolean function whose fair restrictions all satisfy the corrected bound with constant C, every product law satisfies H⁺ ≤ (max(C, 15/2) + 17/8) Δ |
| `endpoints` | `no_endpoint_constant` | No finite C bounds M by C I in any of the three classes below |

The transfer premise includes the function itself. `correctedFair` proves that premise at 15/2 for thresholds. The 35/4 result uses the stronger two-term comparison. No headline theorem requires a gap profile, a coordinate-selection hypothesis, or a local loss estimate from the caller.

## Proof of the upper bounds

- [Sorting](lean/FEI/Order.lean) handles signed weights, ties and zeros. [Relabeling](lean/FEI/Relabel.lean) transports the fair spectrum and pivotal masses back to the original cube.
- [Antichain counts](lean/FEI/Sperner.lean), [slice bounds](lean/FEI/SliceMass.lean) and [Fourier projections](lean/FEI/GapTail.lean) supply the two envelopes for the gap masses. [R10](lean/FEI/GapProof.lean) uses a common affine upper bound on each of 12 intervals of the ratio b/c, followed by a constant cap on [11, ∞). The kernel checks [all 1,023 rows](lean/FEI/GapCheck.lean) and [the interval endpoints](lean/FEI/GapGrid.lean) by integer arithmetic. The [tail estimate](lean/FEI/GapJump.lean) covers every longer gap. No external computation is a proof premise.
- [Selection](lean/FEI/SortedSelect.lean) and [coordinate removal](lean/FEI/AxisPivot.lean) give the 3/10 step on fair restrictions. [Biased removal](lean/FEI/BiasedPivot.lean) uses a [supporting line](lean/FEI/ModeConcave.lean), a [Taylor upper bound](lean/FEI/ModeTaylor.lean) and [verified endpoint inequalities](lean/FEI/PivotCurve.lean).
- [The generator calculation](lean/FEI/LocalLoss.lean) sums [one-bit losses](lean/FEI/OneLoss.lean) along the simultaneous bias path. [Assembly](lean/FEI/Headlines.lean) applies the comparison theorems. [Disjoint substitution](lean/FEI/Forest.lean) yields the full tree result.

## Spectral-superset counterexamples

All three families have positive influence for every stated parameter. The [cube definitions](lean/FEI/Cube.lean) use the ±1 sign of the Boolean indicator and include the empty mask in M.

| Family | Input count | Lower bound on M/I | Theorem |
|---|---:|---:|---|
| Monotone read-once AND/OR | 2^h | 3h/16 | `read_once_counterexamples` |
| Positive weighted threshold | 2^(2d+3) + 1 + d | d/8 | `weighted_counterexamples` |
| Two monotone read-once branches sharing data bits, m ≥ 2 | 1 + 2m + 2^(8m+12) | (3/2)^m / 16 | `read_two_counterexamples` |

## Verification

Run in [lean](lean) with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`). The build reused existing Mathlib and project artifacts.

```sh
export LEAN_NUM_THREADS=3
rg -a --hidden --no-ignore -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' . --glob '!{.lake/**}'
lake build
lake env lean Verify.lean
lake env leanchecker -v FEI Challenge Solution Verify
```

- The [scan](evidence/scan.log) returned 1 with no matches. The [build](evidence/build.log) completed 2,386 jobs with exit 0 and zero warnings.
- The [dependency audit](evidence/verify.log) returned 0. All 34 named checks reported exactly `[propext, Classical.choice, Quot.sound]`. The namespace audit checked 2,231 declarations, including private ones, for any additional dependencies.
- The [independent kernel replay](evidence/replay.log) returned 0 in 762.014 seconds. The 84 module names match all 84 Lean sources, totaling 11,463 lines. [Source hashes](evidence/sources.sha256) agreed before and after the checks and with all 87 archived project files. [Commands and exit codes](evidence/status.json)
