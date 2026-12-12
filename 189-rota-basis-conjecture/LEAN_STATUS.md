# Track 189 · Lean 4.35.0 verification status

**The square theorem is proved for every rank-five matroid.** The [final module](lean/Rota/RankFive.lean) contains the unconditional declaration

```lean
theorem Rota.rank_five (α : Type*) : Rota.Square 5 α
```

[The definition of the square](lean/Rota/Occurrence.lean) expands to

```lean
∀ (M : Matroid α), M.eRank = 5 → ∀ A : Fin 5 → Set α, (∀ i, M.IsBase (A i)) →
  ∃ b : Fin 5 → Fin 5 → α, (∀ i, Set.BijOn (b i) Set.univ (A i)) ∧
    ∀ j, M.IsBase (Set.range fun i => b i j)
```

Each row can be put in an order so that every column is also a basis. Different rows may repeat elements or entire bases. The argument does not require representability or simplicity. The [verifier](lean/Verify.lean) checks both signatures. The final declaration uses exactly `[propext, Classical.choice, Quot.sound]`.

The separate online and extension theorems over fields in the paper are outside this result. The five auxiliary refutations for those arguments remain checked as Boolean refutations.

## All five inputs to the original reduction

| Proved declaration | Type |
|---|---|
| [Rota.Residual.finite_completion](lean/Rota/Mix/Complete.lean) | `Rota.Residual.FiniteCompletion` |
| [Rota.Reduction.end_split](lean/Rota/RankFive.lean) | `Rota.Reduction.EndSplit` |
| [Rota.Reduction.initialization](lean/Rota/Initialize.lean) | `Rota.Reduction.Initialize` |
| [Rota.Reduction.two_defects](lean/Rota/TwoDefects.lean) | `Rota.Reduction.TwoDefects` |
| [Rota.Reduction.last_column](lean/Rota/Progress.lean) | `Rota.Reduction.LastColumn` |

The [original reduction](lean/Rota/Reduction.lean) and [occurrence reduction](lean/Rota/Occurrence.lean) are unchanged. Every input above has a proof. No explicit conjectural premise remains in `Rota.rank_five`.

## How the cases fit together

* **Two-row completion.** [Partition](lean/Rota/Partition.lean), [doubled assignments](lean/Rota/Doubled.lean) and [normalization](lean/Rota/Capacity.lean) give the first pair assignments. The [ten-label model](lean/Rota/Mix/Model.lean) verifies coverage by [nine representatives](lean/Rota/Mix/Cases.lean), chooses a minimum overlap score and a minimum mixed-pair string, and turns a reachable final state into two permutations. The [rank and capacity rules](lean/Rota/Mix/Rules.lean) and [input checker](lean/Rota/Mix/Importer.lean) discharge the cited clauses. [Combining the nine contradictions](lean/Rota/Mix/Complete.lean) also gives `Rota.rank_five_common_three` when three rows span a common set of rank two or three.
* **A shared point or hyperplane.** The two [schedule checks](lean/Rota/Ends/Schedule.lean) give [a flexible arrangement of three rank-four bases](lean/Rota/Ends/Flexible.lean). [The geometry](lean/Rota/Ends/Geometry.lean) identifies the loops of a failed arrangement. [The choice of orientation](lean/Rota/Ends/Choose.lean) either compares ranks in one common projection or shows that eight failures would need at least sixteen distinct outside occurrences. At most thirteen lie outside the twelve labelled entries. [The capacity bound](lean/Rota/Ends/Contribution.lean) and [recombination](lean/Rota/Ends/Join.lean) let [both end cases](lean/Rota/Ends/Split.lean) use two-row completion.
* **No shared set.** [Initialization](lean/Rota/Initialize.lean) reserves two triples, applies [the three-planes lemma](lean/Rota/Three.lean) to the others and extends a Hall matching. [Two defects](lean/Rota/TwoDefects.lean) uses [flat counts](lean/Rota/DefectChoice.lean), [row ordering](lean/Rota/DefectNormalize.lean) and [redistribution](lean/Rota/Redistribute.lean) to produce four independent columns. [The last column](lean/Rota/Progress.lean) is repaired at circuit sizes [two](lean/Rota/ParallelPair.lean), [three](lean/Rota/Repair/ThreeChoice.lean), [four](lean/Rota/Repair/FourChoice.lean) and [five](lean/Rota/Repair/Five.lean). Sizes three and four use the [isolated-donor argument](lean/Rota/Repair/Isolated.lean) and [second-move test](lean/Rota/Repair/Exposure.lean). [The sparse result](lean/Rota/SparseLift.lean) is also exposed separately for arbitrary ground types.

## Certificate inventory

The original 24 refutations and generator were preserved. All 19 main traces have checked matroid interpretations, covering 1,430,962 cited input clauses and 1,010,619 derived clauses. Across all 24 traces there are 1,057,490 derived clauses and 45,736,552 binary resolutions. The resolution rule and raw refutations use only `[propext, Quot.sound]`.

| Main inputs | Cited clauses | Groups of at most 16 |
|---|---:|---:|
| Rank three and three planes | 8,000 | 501 |
| Nine two-row cases | 180,413 | 11,280 |
| Two rank-four schedules | 88,259 | 5,518 |
| Two defects | 159,623 | 9,977 |
| Size-five repair | 331,696 | 20,731 |
| Two isolated and two general repairs | 662,971 | 41,437 |

## Verification on 12 December 2026

Lean v4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `LEAN_NUM_THREADS=3`. There are 144 Lean modules and 19,503 lines, including 63 generated files of 234,043,810 bytes. In a separate directory the suggestion generators in [the build notes](lean/README.md) reproduced the 25 new generated files byte for byte.

[Verify](lean/Verify.lean) checks exactly `[propext, Classical.choice, Quot.sound]` for all 40 named mathematical results. It audits 1,348,689 project declarations and counts the 24 refutations, 1,057,490 derived clauses and the new input proof groups.

| Command from the lean directory | Exit | Result |
|---|---:|---|
| Source ban scan below | 1 | No matches |
| `lake build` | 0 | [Incremental build, zero warnings](lean/audit/build.log), 245.923 s |
| `lake env lean Verify.lean` | 0 | [Signatures, dependencies and inventory](lean/audit/verify.log), 70.776 s |
| `leanchecker -v` | 0 | [First 17 modules](lean/audit/replay-core.log), 273.187 s |
| `leanchecker -v` | 0 | [Size-five certificate modules](lean/audit/replay-five.log), 310.499 s |
| `leanchecker -v` | 0 | [First assembly and size-five repair](lean/audit/replay-final.log), 194.366 s |
| `leanchecker -v` | 0 | [Four more repair certificates](lean/audit/replay-middle.log), 173.368 s |
| `leanchecker -v` | 0 | [Remaining repairs and sparse assembly](lean/audit/replay-three.log), 260.091 s |
| `leanchecker -v` | 0 | [Sparse lift and verifier](lean/audit/replay-lift.log), 36.664 s |
| `leanchecker -v` | 0 | [Nine two-row cases and completion](lean/audit/replay-mix.log), 625.354 s |
| `leanchecker -v` | 0 | [Rank-four schedules](lean/audit/replay-schedule.log), 244.393 s |
| `leanchecker -v` | 0 | [End cases, unconditional theorem and final verifier](lean/audit/replay-result.log), 154.065 s |

```sh
export LEAN_NUM_THREADS=3
lake env leanchecker -v Rota.Sparse Rota.Selection Rota.Transversals Rota.Outside Rota.Initialize Rota.FiniteLists Rota.Fifteen Rota.FifteenMatroid Rota.TwoGates Rota.TwoImporter Rota.TwoRules Rota.TwoCounts Rota.TwoSpecial Rota.DefectChoice Rota.DefectNormalize Rota.Redistribute Rota.TwoDefects
lake env leanchecker -v Rota.Repair.Rules Rota.Repair.Importer Rota.Repair.FiveGates Rota.Repair.FiveSpecial Rota.Repair.FiveRules
lake env leanchecker -v Rota.ParallelPair Rota.Repair.Crossing Rota.Repair.Order Rota.Repair.Donors Rota.Repair.Five Rota.Progress Verify
lake env leanchecker -v Rota.Repair.Guards Rota.Repair.MiddleImporter Rota.Repair.IsolatedThreeGates Rota.Repair.IsolatedThreeRules Rota.Repair.IsolatedFourGates Rota.Repair.IsolatedFourRules Rota.Repair.ThreeGates Rota.Repair.ThreeRules Rota.Repair.FourGates Rota.Repair.FourRules
lake env leanchecker -v Rota.Repair.Gain Rota.Repair.Shape Rota.Repair.Exposure Rota.Repair.Arrange Rota.Repair.IsoCounts Rota.Repair.Isolated Rota.Repair.TenCounts Rota.Repair.ThreeCounts Rota.Repair.FourCounts Rota.Repair.FourChoice Rota.Repair.PairBound Rota.Repair.ThreeDonors Rota.Repair.ThreeChoice Rota.Progress Verify
lake env leanchecker -v Rota.SparseLift Verify
lake env leanchecker -v Rota.Mix.Cases Rota.Mix.Model Rota.Mix.Rules Rota.Mix.Importer Rota.Mix.Residual127 Rota.Mix.Residual133 Rota.Mix.Residual134 Rota.Mix.Residual137 Rota.Mix.Residual140 Rota.Mix.Residual164 Rota.Mix.Residual227 Rota.Mix.Residual231 Rota.Mix.Residual261 Rota.Mix.Complete Rota.EndReduction Verify
lake env leanchecker -v Rota.Ends.Schedule Rota.Ends.Importer Rota.Ends.Twelve Rota.Ends.Reindex Rota.Ends.ScheduleChoice Rota.Ends.ScheduleExistence Rota.Ends.Flexible
lake env leanchecker -v Rota.Ends.Flexible Rota.Ends.Geometry Rota.Ends.Orient Rota.Ends.Choose Rota.Ends.Contribution Rota.Ends.Transport Rota.Ends.Apply Rota.Ends.Parts Rota.Ends.Join Rota.Ends.Shared Rota.Ends.Split Rota.RankFive Verify
rg -a --hidden --no-ignore -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' . --glob '!{.lake/**}'
```

The nine batches cover all 85 new modules and the revised verifier. Later batches supersede earlier replays of the assembly and verifier. The unchanged foundation and certificate declarations were covered by the earlier [full replay](lean/audit/replay-all.log) and [follow-up replay](lean/audit/replay-latest.log), both exit 0. Only a comment in the root import file changed. [Run data](lean/audit/results.json) · [Source hashes](lean/audit/sources.sha256)
