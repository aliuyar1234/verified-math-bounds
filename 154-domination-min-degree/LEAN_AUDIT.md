# Lean audit of Track 154, Round 1

The three declarations below quantify over every finite graph of the stated minimum degree, including disconnected graphs and the empty graph. The public definitions in [Graph.lean](lean/Domination/Graph.lean) use Boolean adjacency on `Fin n`, symmetry, and a false diagonal. Degree counts all adjacent vertices. A dominating list contains each vertex or a neighbor of it. The proofs are in [Domination.lean](lean/Domination.lean).

```lean
theorem domination_min_degree_5 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 5 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 3104 * D.length ≤ 1019 * n

theorem domination_min_degree_6 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 6 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 400 * D.length ≤ 121 * n

theorem domination_min_degree_4 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 4 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 369 * D.length ≤ 133 * n
```

The degree-four theorem verifies the report's coefficient. Section “Result and comparisons” of [R1_REPORT.md](R1_REPORT.md) records a stronger announced bound of `16/45`. The Lean judgments establish the graph inequalities. Historical priority is a separate question.

## Proof map

All module names in the table are relative to [lean/Domination](lean/Domination).

| Report section | Modules | What the kernel verifies |
|---|---|---|
| 1. Potential and accounting | `Graph`, `Sums`, `Accounting`, `Incidences`, `Certificates` | Exact change of potential under a batch of selections, payment per lost incidence even for shared neighbors, row weights and arithmetic, and termination by strictly decreasing potential. |
| 2. High-degree moves | `BlueMoves`, `WhiteMoves`, `HighDegree`, `DistanceThree` | Actual moves at large white and blue degrees, mixed degrees, triangles, and distance three. The two endpoints at distance three can be selected simultaneously. Each middle vertex earns one extra blue-weight decrement, and the code proves that decrement equals the required rate for all rows. |
| 2. Regular components | `Components`, `Regular`, `RegularBlock`, `RegularCover`, `RegularOrdinary`, `Layers`, `PartialCover`, `SmallRegular`, `Reduction` | Existence of the regular block, its order bounds and parity, the greedy neighborhood recurrence, all four exceptional cases, and the descending induction to white degree at most two and blue degree at most three. |
| 3. Low-degree moves | `LowDegree`, `Paths`, `Cycles`, `Pieces`, `TerminalState`, `Reserved`, `ParallelSpecials`, `CycleMoves`, `Squares` | Construction of the white-component partition, actual dominating choices on paths and cycles, the parallel-special bound, the square and heptagon exclusions, and all three square-hit cases. |
| 4. Finite choices and edge profiles | `Profiles`, `Counting`, `EdgeExpectation`, `Marks`, `EdgeProfiles` | Exhaustiveness for admissible profiles by sorting, enumeration counts of 30, 245 and 598, attained minima in each column, and exact counts of assignments missing an endpoint. This includes shared isolates and isolates with no retained incidence. |
| 4. Discharging and completion | `Shares`, `Discharge`, `Completion`, and the public root module | Each blue vertex can fund its assigned shares. The total charge covers the expected size of an actual completion. Finite averaging yields a particular dominating set. The root module applies the argument to all three rows and reduces the coefficients. |
| 5. Shared-isolate example | `ClaimF` | A simple graph on 155 vertices has minimum degree at least five. For the indicated two-vertex move, the old potential goes from 2824 to 2664. The drop is 160 and the required drop was 210. |

## Reproduction

Run the commands below inside `lean/`. The project pins Lean 4.34.0 at commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. The external package list in [lake-manifest.json](lean/lake-manifest.json) is empty. The only import outside the project is Lean's bundled `Init`.

The build started after `~/.elan/bin/lake clean`. Each command was timed separately with `/usr/bin/time -p`. Times are in seconds.

| Command | Exit | Real | User | System | Result |
|---|---:|---:|---:|---:|---|
| `~/.elan/bin/lake build` | 0 | 134.65 | 30.38 | 14.06 | 39 jobs, zero warnings and zero errors |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 2.19 | 0.20 | 0.33 | Three exact type checks and 45 axiom reports, zero warnings and zero errors |
| `~/.elan/bin/lake env leanchecker Domination` | 0 | 51.63 | 21.68 | 14.95 | Passed silently |

The original Python verifier also returned `PASS`, including 140 move inequalities and 873 endpoint profiles. The Lean project has no dependency on that program. The SHA-256 digests of the two supplied inputs matched before and after the formalization.

```text
220104e6ddacdeea6a1f33f81fd57c7f28db88c0c0d60ae00aaa9598271464ee  R1_REPORT.md
978cd8daa0dd515e148d472832ee50f0b9d01196ec496d70eaadbcfdd14dfe45  verify_r1.py
```

## Forbidden-token scan

Run from the Track 154 directory.

```sh
rg -n --hidden --glob '!**/.lake/**' --glob '*.lean' '(\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\bimplemented_by\b|@\[extern\b)' lean
```

The command produced empty stdout and stderr. Its exit code was 1, which is ripgrep's result for zero matches.

## Exact axiom output

[Verify.lean](lean/Verify.lean) checks each exported target against its requested type before printing axiom dependencies. Every reported dependency belongs to the permitted set. The complete output of its 45 `#print axioms` commands follows.

```text
'domination_min_degree_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'domination_min_degree_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'domination_min_degree_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.domination_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.good_move_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.total_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.blue_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.edge_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.cycle_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.isolate_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.parallel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.square_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Terminal.no_special_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.pieces_of_no_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.finish_of_good_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.residual_drop' depends on axioms: [propext, Quot.sound]
'Domination.incidence_budget' depends on axioms: [propext, Quot.sound]
'Domination.large_white_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.stage_blue_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.mixed_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.triangle_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.distance_three_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Regular.greedy_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.RegularBlock.no_four_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.RegularBlock.four_eleven_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.regular_component_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.degree_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.path_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.blue_three_at_isolate_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.blue_two_isolates_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.head_certificates' depends on axioms: [propext, Quot.sound]
'Domination.local_certificates' does not depend on any axioms
'Domination.charge_certificates' does not depend on any axioms
'Domination.pathCenters_cover' depends on axioms: [propext, Quot.sound]
'Domination.cycle_cost_ratio' depends on axioms: [propext, Quot.sound]
'Domination.Profiles.profile_counts' does not depend on any axioms
'Domination.Profiles.every_admissible_edge_paid' depends on axioms: [propext, Quot.sound]
'Domination.Profiles.table_attained' depends on axioms: [propext]
'Domination.Counting.edge_expected_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.Counting.affordable_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domination.ClaimF.min_degree' depends on axioms: [propext, Quot.sound]
'Domination.ClaimF.concrete_residual' depends on axioms: [propext, Quot.sound]
'Domination.ClaimF.shared_isolate_counterexample' depends on axioms: [propext, Quot.sound]
'Domination.ClaimF.counterexample' depends on axioms: [propext, Quot.sound]
```
