# Track 157 Lean audit

The degree-four, degree-five, and degree-table results are theorems about **every** finite simple triangle-free graph at the indicated degree cap and **every** natural vertex weight. The witness is a list of distinct, pairwise nonadjacent vertices. The statements include the empty graph and the all-zero weight function. The graph, degree, independence, and weight definitions are given in [Graph.lean](lean/FractionalChromatic/Graph.lean).

## Exact graph statements

The two sharper bounds have the following signatures. [Bounds.lean](lean/FractionalChromatic/Bounds.lean)

```lean
theorem weighted_indep_triangle_free_deg4 {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ 4) (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      8018 * weightSum w I ≥ 2323 * weightSum w (List.finRange n)

theorem weighted_indep_triangle_free_deg5 {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ 5) (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      31899 * weightSum w I ≥ 8240 * weightSum w (List.finRange n)
```

The table theorem uses membership in an explicit list of 13 triples to select the constants. Its only graph assumptions are triangle-freeness and the selected degree cap. All rows use `q = 10000`. The table entries below are the numerators of the fractional chromatic upper bounds `p/q`. [QuadratureCore.lean](lean/FractionalChromatic/QuadratureCore.lean)

```lean
open FractionalChromatic in
theorem weighted_indep_triangle_free_table {d p q n : Nat} (row : (d,p,q) ∈ Quadrature.table)
    (G : SimpleGraph n) (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ d)
    (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      p * weightSum w I ≥ q * weightSum w (List.finRange n)
```

| Degree cap | Numerator | Degree cap | Numerator |
|---:|---:|---:|---:|
| 4 | 34516 | 11 | 60332 |
| 5 | 38713 | 12 | 63577 |
| 6 | 42674 | 13 | 66754 |
| 7 | 46454 | 14 | 69870 |
| 8 | 50087 | 15 | 72931 |
| 9 | 53600 | 16 | 75942 |
| 10 | 57010 | | |

`degree_four_strict_threshold` proves `(8018 : Rat) / 2323 < 7/2`. These Lean statements establish the weighted formulation. For rational nonnegative weights, clearing denominators gives the same inequality. The report gives the connection to real weights and the fractional-coloring linear program. Real-weight approximation, linear-programming duality, literature comparisons, and historical priority are outside the formal claims audited here.

## How the proof reaches a bare graph

1. **Regular completion.** Lean doubles the graph and matches the deficient vertices to their copies. After `d` rounds the original graph embeds as an induced subgraph of a triangle-free regular graph on `2^d * n` vertices. Extending weights by zero and restricting the independent set gives the original weighted inequality. [Regularization.lean](lean/FractionalChromatic/Regularization.lean)
2. **Local gain.** The finite rational kernel satisfies the required differential inequality by an algebraic identity and a right-endpoint sum. Lean proves the path remainder bound, superadditivity, and the graph identity that allows two paths to have a common endpoint. The resulting `local_gain` theorem applies to each vertex of a regular triangle-free graph at every rational point of the cube. [GridKernel.lean](lean/FractionalChromatic/GridKernel.lean) · [PathRemainder.lean](lean/FractionalChromatic/PathRemainder.lean) · [LocalGain.lean](lean/FractionalChromatic/LocalGain.lean)
3. **Cutoff 28.** The proof counts total and internal coefficients for each monomial and its extensions. It proves the exact monomial deletion identity, the compensation inequality, and the lower bound at the all-ones vector. The root monomial has degree four and 24 further levels reach the cutoff. The efficient row computation is proved equal to the scalar recurrence. [Monomials.lean](lean/FractionalChromatic/Monomials.lean) · [Compensation.lean](lean/FractionalChromatic/Compensation.lean) · [MomentBounds.lean](lean/FractionalChromatic/MomentBounds.lean)
4. **Rational deletion induction.** The implementation replaces the compactness argument with finite rational updates. A positive step `e` changes coordinate `aᵢ` to `aᵢ (1 + e bᵢ) / (1 + e d)`, where `bᵢ` is the neighbor mass. Normalization restores the largest coordinate to one and can only increase the potential. If no vertex deletion pays a given integer threshold, the potential improves by a fixed positive amount on the same support for a sufficiently small rational step. A bounded rational potential cannot improve by that amount indefinitely. Induction on the support then proves the existence of the required independent set. The kernel estimate has a uniform quadratic error, including for arbitrarily small live coordinates. [Deletion.lean](lean/FractionalChromatic/Deletion.lean) · [Move.lean](lean/FractionalChromatic/Move.lean) · [Ascent.lean](lean/FractionalChromatic/Ascent.lean)
5. **The sharper rational thresholds.** A single explicit grid of `3,298,534,883,328` steps works for all rows. It is divided into 24 equal blocks. On each block a degree-at-most-16 polynomial certifies a lower bound for each discrete increment. Lean clears the positive denominator and bounds the residual polynomial on the whole block using its integer coefficients. Summing the increments telescopes. This checks the actual finite sum without evaluating trillions of terms and includes all fixed-point rounding in the residual check. Lean also proves that the homogenized summand gives exactly the kernel and path correction in the graph theorem. [QuadratureCore.lean](lean/FractionalChromatic/QuadratureCore.lean) · [Quadrature.lean](lean/FractionalChromatic/Quadrature.lean) · [StartingValue.lean](lean/FractionalChromatic/StartingValue.lean)

## The 13-vertex lower example

The explicit circulant uses edges of cyclic difference `±1` or `±5`. The following results quantify over all lists representing independent sets. The upper bound uses a proved include-or-exclude recursion. The lower example therefore forces `13*q ≤ 4*p` for any universally valid weighted ratio `p/q` at degree four. It leaves a gap between the example and the universal upper bound. [Circulant.lean](lean/FractionalChromatic/Circulant.lean)

```lean
c13_triangle_free : TriangleFree c13_1_5
c13_regular : ∀ v : Fin 13, degree c13_1_5 v = 4
c13_indep_upper : ∀ I : List (Fin 13), I.Nodup → IsIndep c13_1_5 I → I.length ≤ 4
c13_indep_four : ([0,2,4,6] : List (Fin 13)).Nodup ∧
  IsIndep c13_1_5 [0,2,4,6] ∧ ([0,2,4,6] : List (Fin 13)).length = 4
```

## Girth seven

Lean checks the **exact polynomial certificate**. It defines `q₁ = 1 − x` and uses `qᵢ₊₁ = 1 − primitive(qᵢ³)` twice, taking zero constant term in the primitive. It proves that differentiating that primitive returns the original polynomial and that the definite integral is the difference of the endpoint values. The separate step from this number to an inclusion probability and a weighted independent set on every girth-seven graph remains a paper proof. [Girth.lean](lean/FractionalChromatic/Girth.lean)

```lean
GirthSeven.integral_q₃ :
  GirthSeven.integral01 (GirthSeven.power GirthSeven.q₃ 4) =
    (50140097512491670794133 : Rat) / 162701549018239795200000
GirthSeven.marginal_gt :
  (200 : Rat) / 649 < GirthSeven.integral01 (GirthSeven.power GirthSeven.q₃ 4)
GirthSeven.reciprocal_lt :
  1 / GirthSeven.integral01 (GirthSeven.power GirthSeven.q₃ 4) < (649 : Rat) / 200
```

## Replay

The project pins Lean 4.34.0. The installed release identifies commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` and Lake `5.0.0-src+293d5d0`. The package manifest has an empty dependency list. The code imports Lean's bundled libraries and project modules. The verifier checks the three bare graph signatures, literal table, circulant statements, and exact polynomial values. It calls `Lean.collectAxioms` on every project declaration, including private helpers and generated declarations, and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. [Verify.lean](lean/Verify.lean)

Run these commands from the track directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake clean
lake build
lake env lean Verify.lean
lake env leanchecker FractionalChromatic
python3 -B ../verify_r1.py
```

The named checker target covers the root and all project modules under its prefix. Lean's standalone checker replays their declarations with the kernel. A successful invocation is silent.

## Verification results

Measured on 4 December 2026 on arm64 macOS. After `lake clean`, the build tree contained zero `.olean` files. The clean build produced one for each of the 31 project library modules.

| Command | Exit | Wall time | Result |
|---|---:|---:|---|
| `lake build` | 0 | 225.85 s | 33 jobs, zero warnings, zero errors |
| `lake env lean Verify.lean` | 0 | 26.82 s | All signatures, the shared grid witness, and the declaration audit passed |
| `lake env leanchecker FractionalChromatic` | 0 | 170.59 s | Empty standard output and standard error |
| `python3 -B ../verify_r1.py` | 0 | 3.15 s | `PASS` |

The verifier printed the following count.

```text
Audited 1031 declarations including 776 theorems across 30 declaration-bearing modules.
```

| Theorems printed by `#print axioms` | Dependencies |
|---|---|
| `weighted_indep_triangle_free_deg4`, `weighted_indep_triangle_free_deg5`, `weighted_indep_triangle_free_table`, `degree_four_strict_threshold` | `propext`, `Classical.choice`, `Quot.sound` |
| `c13_triangle_free`, `c13_regular` | Empty |
| `c13_indep_four` | `propext` |
| `c13_indep_upper`, `c13_universal_lower` | `propext`, `Classical.choice`, `Quot.sound` |
| `GirthSeven.integral_q₃`, `GirthSeven.marginal_gt`, `GirthSeven.reciprocal_lt` | `propext`, `Classical.choice`, `Quot.sound` |

An exact substring scan of all 32 Lean source files, including `Verify.lean`, found zero occurrences of any forbidden token. The scan covered `sorry`, `admit`, `axiom ` (with the trailing space), `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `ofReduceBool`, `trustCompiler`, and `partial def`.

The separate Python run checked 5,789 labeled triangle-free graphs on six vertices with 370,496 binary profiles, 3,000 further graphs with 6,000 weighted profiles, and 194 named-graph weighted checks. The Lean proof quantifies over arbitrary finite order.

| Input | SHA-256 |
|---|---|
| `R1_REPORT.md` | `045cf4dfebe7ed1d6479e807a118c922a311f29fce47297aaf8e9045cfc253c8` |
| `verify_r1.py` | `63e0b6d4e28277fb3fdd4a326596c4f3ec8cb3e0e25721ee47058e5b4a04abf6` |
