# Track 132 Lean audit

Both requested theorems passed the Lean build and full kernel replay on 2026-12-04. The two public statements are in [Verify.lean](lean/SpencerDiscrepancy/Verify.lean). Both quantify over every positive natural number `n` and every real matrix `A : Fin n → Fin n → ℝ` satisfying `∀ i j, |A i j| ≤ 1`. Each produces a signing `e : Fin n → ℝ` with `∀ j, e j = 1 ∨ e j = -1`.

| Declaration | Upper bound on each absolute row sum |
|---|---|
| `spencer_discrepancy_all_n` | `(2833771 / 1000000 : ℝ) * Real.sqrt n` |
| `spencer_discrepancy_asymptotic` | `(2833183 / 1000000 : ℝ) * Real.sqrt n + 213 / 1000` |

The [phase theorem](lean/SpencerDiscrepancy/Phases.lean) retains the uniform rational coefficient 2.833770984. That gives a strict margin below 2.833771. For a fixed dimension, choosing the witness for the tighter bound also gives a single signing satisfying both inequalities.

## Proof and certificate counts

| Certificate | Branch A | Branch B |
|---|---:|---:|
| Quadratic cells | 8,875 | 6,236 |
| Cell modules, up to 128 successive cells each | 70 | 49 |
| Heat-wall endpoints | 142 | 138 |
| Heat-wall intervals | 141 | 137 |
| Rounding temperatures | 17 | 17 |
| Signed one-coordinate moment certificates | 34 | 34 |
| Finite terminal probability intervals | 49 | 15 |
| Terminal probability endpoints | 50 | 16 |
| One additional interval down to zero, excluding zero | `0 < p ≤ 2⁻³⁷` | `0 < p ≤ 2⁻⁸` |
| Terminal clock | `70083509 / 19144125` | `160854389 / 45045000` |

The profile data use the original uniform-step construction. Lean checks the exact endpoint coordinates, function values, slopes, curvatures, and clipped quadratic tests with integer arithmetic. A real interpolation lemma extends each endpoint comparison to the whole cell. The moment verifier uses dyadic subdivision and a lower bound for Horner evaluation. The terminal price proof compares a tangent of the entropy term with a chord of the concave regularizer. This reduces the number of probability intervals while covering every positive probability. The smallest probabilities use the exact logarithmic prefix.

For dimensions 1 through 23 a finite exponential-moment proof gives the stronger coefficient 2.8. For larger dimensions the two compact-descent arguments and rounding give the branch formulas from R2. The final scalar comparison splits at the rational number `293386 / 100000000` in the variable `1 / √n`.

## Module map

All module names in the table have prefix `SpencerDiscrepancy.`. The [root module](lean/SpencerDiscrepancy.lean) imports `Verify`.

| Modules | Responsibility |
|---|---|
| `Cells.Checker`, `Cells.Soundness` | Integer verifier, soundness, real interpolation |
| `Cells.A`, `Cells.B`, each branch’s `Parameters` and `BlockNNN` modules | Scaled integer input, contiguous chains, length proofs |
| `Caps`, `Profile`, `ProfileFunction`, `CellLookup` | Pointwise cap, concrete profiles, glued derivatives, indexed evaluation |
| `Conjugate`, `DualAtoms`, `Dual` | Inverse slope, explicit conjugate values, primal maximum, scalar multiplier and strong duality |
| `LocalQuadratic`, `ProfileSupport`, `SecondDifference` | Quadratic supports, treatment of both sides of joins, fixed-multiplier perturbation |
| `Spectral`, `PairedDirection`, `Face`, `Signed` | Trace in a constrained subspace, capped weights, free directions and signed rows |
| `Heat`, `HeatPath`, `Wall` | Heat equation, wall budgets, path derivatives and interval comparison |
| `WallData.A`, `WallData.B`, each branch’s `Lift`, `NodesNN`, `LeavesNN` | Concrete wall checks on the full real interval |
| `Descent`, `Initial`, `InitialPotential` | Compact minimization with energy penalty and the initial heat descent |
| `Clock`, `FaceMotion`, `FaceDescent` | Left-hand clock increments, feasible motions and both middle-stage descents |
| `FiniteSigns`, `SmallDimensions`, `Rounding` | Finite product weights, small dimensions, rowwise conditional Jensen |
| `Moments`, `PolynomialCheck`, `MomentExtension` | Taylor enclosures, polynomial nonnegativity, reflection and convexity |
| `MomentData.A`, `MomentData.B`, each branch’s `TNNNeg` and `TNNPos` | All signed temperatures and the moment bound for every allowed matrix entry |
| `LogBounds`, `Terminal`, `TerminalData.A`, `TerminalData.B`, each branch’s `Parameters`, `CostsNN`, `LeavesNN` | Logarithm enclosures and the complete row-probability price proof |
| `Endgame`, `Envelope`, `Reduction`, `Phases`, `Verify` | Sign rounding, coefficient comparison, combination of dimension ranges, public theorems |

The cell blocks run from `000` through `069` for A and from `000` through `048` for B. The moment indices run from `00` through `16`. Both wall tables use node and leaf modules `00` through `17`. The terminal cost and leaf modules run from `00` through `08` for A and from `00` through `02` for B.

All 336 project modules are reachable from the root module. A separate export to a temporary directory reproduced all 297 generated Lean files byte for byte.

The four exporters [cells](generate_lean_cells.py), [moments](generate_lean_moments.py), [heat wall](generate_lean_wall.py) and [terminal prices](generate_lean_terminal.py) produce ordinary Lean source. Lake and the kernel can check the exported source data without running Python.

## Reproduction

The package pins Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` (tag `v4.34.0`). The dependency directory was copied to the track using APFS clone-on-write. The initial import of all Mathlib built only the one smoke-test module. The clone took 97.51 seconds and the smoke build took 73.09 seconds on this machine.

From the [Lean project directory](lean/), run the following commands.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env leanchecker SpencerDiscrepancy.Verify
~/.elan/bin/lake env leanchecker SpencerDiscrepancy
~/.elan/bin/lake env lean SpencerDiscrepancy/Verify.lean
rg -n --glob '*.lean' --glob '!.lake/**' \
  '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial)\b|Lean\.(ofReduceBool|trustCompiler)' .
```

The full-prefix checker replays the project modules, including generated certificate modules. The last command checks the project sources and returns exit status 1 when it finds zero matches.

## Observed verification

| Command | Exit code | Elapsed wall time |
|---|---:|---:|
| `lake build` | 0 | 78.88 s |
| `lake env leanchecker SpencerDiscrepancy.Verify` | 0 | 82.27 s |
| `lake env leanchecker SpencerDiscrepancy` | 0 | 1,546.35 s (25 min 46.35 s) |
| Separate import, exact-type assignments and axiom check | 0 | 35.14 s |
| Project-source scan for forbidden terms | 1 (zero matches) | — |

The final build was incremental. It rebuilt zero Mathlib modules and produced all 336 project oleans. The build reported style-linter warnings and zero admitted-proof warnings. The two checker runs and the separate type check started concurrently.

Lean printed the following dependencies for the two exact requested declarations and the stronger internal bound.

```text
'spencer_discrepancy_all_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'spencer_discrepancy_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpencerDiscrepancy.signed_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Local run records include the [build output](lean/.lake/build-final.log), [theorem-module replay](lean/.lake/checker-verify-final.log), [full project replay](lean/.lake/checker-root-final.log), and [signature and axiom check](lean/.lake/signatures-final.log).
