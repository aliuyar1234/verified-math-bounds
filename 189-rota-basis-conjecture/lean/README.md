# Track 189 in Lean

[Rota.rank_five](Rota/RankFive.lean) proves Rota’s basis conjecture for every rank-five matroid. It accepts five bases with repeated entries across rows and returns an ordering of each base making every column a base.

```lean
import Rota.RankFive

#check Rota.rank_five
#print axioms Rota.rank_five

example (α : Type*) : Rota.Square 5 α := Rota.rank_five α
```

[Verification status and replay commands](../LEAN_STATUS.md) cover the full square theorem. The paper’s additional online and extension results remain separate.

## Checking the project

Run from this directory with Lean 4.35.0. The Mathlib revision is pinned by the Lake manifest. The generated inputs are present, so the build needs no SAT solver, Python, or external proof files.

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=3
lake build
lake env lean Verify.lean
lake env leanchecker -v Rota RotaGen Verify
```

The certificate modules together take about 15 GiB of compiled storage. On a shared machine, individual certificate targets can be built first with commands such as `lake build Rota.Certificates.RepairFour`. The two largest traces are split into consecutive modules. [Verify](Verify.lean) checks the signatures, counts all proof lines, and audits the dependencies of all project declarations.

## Reading the results

* Import `Rota.RankFive` for the full mathematical development. The root module `Rota` is a dependency of the prefix argument. [Occurrence](Rota/Occurrence.lean) defines the square using Mathlib bases and row bijections. The finite board uses distinct positions even for repeated elements.
* [Three](Rota/Three.lean) connects the rank-three and three-planes refutations to actual matroids. [Common](Rota/Common.lean) constructs both smaller squares and recombines their columns.
* [Prefix](Rota/Prefix.lean) establishes capacity when only three rows have the shared set. [Residual](Rota/Residual.lean) states exactly what is needed on ten labels. [Partition](Rota/Partition.lean) and [Doubled](Rota/Doubled.lean) prove the partition and normalization used there.
* [Initial](Rota/Initial.lean) constructs two rainbow bases in the sparse case. [Initialize](Rota/Initialize.lean) arranges the remaining fifteen entries via [selection](Rota/Selection.lean), [three transversals](Rota/Transversals.lean) and [Hall matching](Rota/Outside.lean).
* [TwoDefects](Rota/TwoDefects.lean) improves two dependent columns using the [donor choice](Rota/DefectChoice.lean), [normalization](Rota/DefectNormalize.lean) and [redistribution](Rota/Redistribute.lean) proofs. [ParallelPair](Rota/ParallelPair.lean) eliminates dependent pairs in the final column.
* [Progress](Rota/Progress.lean) combines these results with [Reduction](Rota/Reduction.lean). The [size-three](Rota/Repair/ThreeChoice.lean), [size-four](Rota/Repair/FourChoice.lean) and [size-five](Rota/Repair/Five.lean) repairs complete the sparse case. The [sparse result](Rota/SparseLift.lean) works over arbitrary ground types.
* [Two-row completion](Rota/Mix/Complete.lean) proves the shared-set case at ranks two and three. The two other shared ranks use a [rank-four schedule](Rota/Ends/Flexible.lean), an [orientation choice](Rota/Ends/Choose.lean), the [capacity calculation](Rota/Ends/Contribution.lean) and [recombination](Rota/Ends/Join.lean). [The split proof](Rota/Ends/Split.lean) discharges both cases using the same two-row result.

## Certificate boundary

The proofs in `Rota/Certificates` establish that specific conjunctions of clauses have no valuation. The input conjunction for each trace contains only the original clauses actually cited. Each imported line is a separate theorem. [The generator](RotaGen.lean) reads the hint lists backwards and builds applications of [binary resolution](RotaGen/Resolution.lean). It computes intermediate clause bitsets and proposes a pivot. The kernel checks the resulting proof terms, including conversion to the claimed clause and the final empty clause.

The two [nine-label](Rota/Nine.lean) bridges and the [two-defect rules](Rota/Fifteen.lean) derive every cited input of those three certificates. [TwoImporter](Rota/TwoImporter.lean) checks proposed applications against the input conjunctions in blocks of 16. The [gates](Rota/TwoGates.lean) have explicit propositional meanings. [TwoCounts](Rota/TwoCounts.lean) and [TwoSpecial](Rota/TwoSpecial.lean) verify the counter, selection and sorting conditions. The [size-five repair](Rota/Repair/Five.lean) adds a fourth verified connection. It uses [donor selection](Rota/Repair/Donors.lean), [line exclusions](Rota/Repair/Crossing.lean), [profile minimization](Rota/Repair/Order.lean) and [input rules](Rota/Repair/Rules.lean) for 331,696 cited clauses. The [four further interpretations](Rota/Repair/MiddleImporter.lean) handle 662,971 inputs, including the two [isolated-donor cases](Rota/Repair/Isolated.lean). The [two-row argument](Rota/Mix/Model.lean) reduces the doubled assignments to [nine cases](Rota/Mix/Cases.lean), then minimizes overlap and the mixed-pair profile. [The rules](Rota/Mix/Rules.lean) and [input checker](Rota/Mix/Importer.lean) cover 180,413 cited inputs in these nine cases. The [rank-four interpretation](Rota/Ends/Twelve.lean) and [schedule rules](Rota/Ends/Schedule.lean) cover the remaining 88,259 cited inputs. The full proof uses all 19 main traces. The five auxiliary traces only have Boolean refutations in this project.

To regenerate the data next to the original read-only track inputs, run the following from this directory. The scripts use the standard library and read the parent directory's Python generator and traces. Regeneration is optional.

```sh
python3 -B scripts/translate.py
python3 -B scripts/nine.py
python3 -B scripts/two.py
python3 -B scripts/repair.py
python3 -B scripts/middle.py
python3 -B scripts/ten_counts.py
python3 -B scripts/factors.py
python3 -B scripts/residual.py
python3 -B scripts/schedules.py
```
