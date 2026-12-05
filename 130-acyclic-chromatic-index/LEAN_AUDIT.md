# Track 130 Lean audit

Lean 4.34.0 verified all four requested results. The 42-edge construction works for every natural depth. The coloring theorem applies to every finite simple graph of maximum degree at least two and to arbitrary finite edge lists. The counterexamples concern the papers’ witness count, sibling assertion, coupling inequality and last-write estimate. The three numerical upper bounds for graph coloring remain unresolved by those counterexamples.

The proof-step attributions follow the frozen versions identified in the two track reports. [Track R1](R1_PROOF.md) · [Track R2](R2_PROOF.md) · [KLS v1](https://arxiv.org/abs/2602.14859v1) · [FLM](https://arxiv.org/abs/1912.04436) · [GKPT v9](https://arxiv.org/abs/1407.5374v9)

## Verified results

| Claim | Kernel-checked result |
|---|---|
| KLS Lemma 7 | On a fixed simple graph with 42 edges and maximum degree 3, each word of length r over five symbols gives a positive-probability, terminating run with exactly 2r+1 calls. Every word has the same padded unordered witness shape. The chronological validation triples distinguish all words, and the validator replays every run. The ratio 5ʳ/4ʳ tends to infinity. |
| KLS Corollary 1(2) | The explicit 12-vertex graph has 15 edges and maximum degree 4. The parent creates two sibling calls. Their cycles intersect in exactly the edge joining vertices 0 and 1. Every individual write preserves properness and square avoidance, and the final coloring is acyclic. |
| FLM inequality (4.7) | The finite rational trajectory distributions on the hexagon each have mass one. The probability of exactly two main calls is 15/4096. The probability of two successful checks on the repeated validator input is 1/1296. Thus the printed inequality fails for this instance. |
| GKPT Lemma 4 and its use by FLM | After the same specified sixteen assignments, the mass of the phase-two color-5 event divided by the prefix mass is at least 8429569/50577408 under GKPT, and at least 131713/790272 under FLM. Each exceeds 1/6. These are lower bounds on the full event. |
| Codegree theorem | Put d = Δ−1 and m = min(d, maximum common-neighbor count over distinct vertices). Lists of size at least 2d + bd + m/[b(b²−1)] admit a proper acyclic coloring for every real b > 1. Each edge deletion has count ratio at least bd. Taking b = (1+√5)/2 gives 4d. When 5m ≤ d, taking b = 4/3 gives ⌈1481d/420⌉ < 3.527d+1. |

## Model conventions

The finite witnesses number edges by their position in an explicit list of unordered endpoint pairs. A state stores zero for an uncolored edge and c+1 for zero-based color label c. The KLS sibling instance uses 16 colors, a concrete sufficiently large palette. The petal instance uses eight. Each call writes its entire scope in the specified edge order, including assignments that keep the old color.

The cycle enumerator starts at the least vertex and takes the direction having smaller second than last vertex. Its completeness lemma applies to any such simple vertex listing. A separate computation checks the returned listings on all four graphs. Local move constraints come from actual edge incidence and four-cycles. A word’s witness shape is a balanced-parenthesis encoding with sorted, leaf-padded children.

Every random draw has finitely many equally weighted branches. A trajectory’s weight is the product of their reciprocals. The hexagon validator continues with its second recoloring even if a check fails. The main process stops at termination or immediately after the second recoloring, when exact termination at two calls is observable. The draw-capacity theorems verify the required two and six available options on the two probability witnesses.

On the 17-edge graph the prefix J specifies the first sixteen initial writes. The initial write to the probe comes next. The prefix has probability 1/1405871470483200 under GKPT and 1/2821109907456 under FLM. Following its verified branch indices leaves the complete continuation tree. The phase-two query uses two private edges of D, whose only eligible octagon is D. The probe lies outside D.

For the universal theorem, an assignment has support exactly the edge set, uses a listed color on each edge, and assigns distinct colors to distinct incident edges. Mathlib’s `SimpleGraph.IsAcyclic` checks the subgraph induced by any pair of colors. The proof bounds the number of failed extensions by deleting all but two edges of an alternating path. The two retained colors determine the erased assignments and the trial color.

## Module map

All module names below have the prefix `AcyclicIndex.`. The package entry point is [AcyclicIndex.lean](lean/AcyclicIndex.lean).

| Modules | Responsibility |
|---|---|
| FiniteGraph, Enumeration, CycleTables, Graphs, Octagons | Explicit simple graphs, cycle enumeration and its checks, four-cycle constraints, Mathlib edge counts and degrees, direct uniqueness of anchored octagons. |
| Probability, Trajectory, Writes, Availability | Uniform finite trees, trajectory weights, normalization, legal writes, single-path lower bounds and palette capacity. |
| KLS, Petals, Sibling, KLSProbability | Recursive calling and return semantics, witness shape, validator, fixed graphs, all-depth injection and path positivity. |
| Hexagon, LastWrite, Conditioning, Witness | Main and validator policies, exact event masses, prefix conditioning, seed and pivot selection, sibling invariant checks and growth rate. |
| Colorings, Available, Paths, Erasure, Route | List assignments and restrictions, short obstructions, bounded path enumeration, injective reconstruction and extraction of a long alternating path. |
| Extensions, Counting, Bounds, Universal, Corollaries | Counts of legal trials, iterated edge deletion, scalar estimates, induction on all edge subgraphs and the two numerical list-coloring corollaries. |
| Verify | Axiom inspection for all 102 public theorem declarations. |

## Verification

Verification finished at 2026-12-04T20:19:46+01:00. The local package uses the prebuilt Mathlib v4.34.0 package tree and the original toolchain pin. The manifest retains the dependency records and names the new root package `AcyclicIndex`. Mathlib is pinned to commit `5ed2965256430c3649e86755f9576b54eca72435`. The timed build started with an empty project build directory and reused the compiled dependencies. The build log reports only project modules being built.

| Command, run in `lean/` | Exit | Wall time |
|---|---:|---:|
| `~/.elan/bin/lake build` | 0 | 599.41 s |
| `~/.elan/bin/lake env leanchecker AcyclicIndex.Verify` | 0 | 137.10 s |
| `~/.elan/bin/lake env leanchecker AcyclicIndex` | 0 | 213.13 s |
| `~/.elan/bin/lake env lean AcyclicIndex/Verify.lean` | 0 | 85.19 s |

The library replay checks the `AcyclicIndex` module prefix, including the implementation modules. The source scan below produced zero matches. Its exit status was 1, the ripgrep status for no matches. The build emitted 1 ordinary linter notice and zero proof-placeholder warnings. The ordinary notice flags the unused decidable-color-equality parameter of `fiber_bound`. The coverage check compared the public declarations in the source files against every axiom report.

~~~sh
rg -n --glob '*.lean' '\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|partial|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b' AcyclicIndex.lean AcyclicIndex
~~~

Source snapshot SHA-256 is `f10675663164e3e28781dd0df594fdffcaf2b3e62f869a89cb4a011083d780ec`. It covers the sorted relative paths and contents of the Lean sources, Lake configuration, manifest and toolchain pin, with a zero byte after each path and each file.

## Frozen public statements

The excerpts preserve the source notation and namespaces of their modules. `threshold`, `capped`, `Z`, `Proper`, and `Acyclic` have the meanings given above.

**KLS**

~~~lean
theorem petals_graph_size : KLS.Petals.graph.simpleGraph.edgeFinset.card = 42 ∧
    KLS.Petals.graph.simpleGraph.maxDegree = 3
~~~

~~~lean
theorem Petals.positive_family (r : Nat) :
    ∃ f : (Fin r → Fin 5) → Forest, Function.Injective f ∧
      Function.Injective (fun w => (f w).inputs) ∧
      (∀ w v, (f w).shapes = (f v).shapes) ∧
      ∀ w, (f w).inputs.length = 2*r+1 ∧ 0 < (f w).executionWeight Petals.machine Petals.initial (fun _ => 1) ∧
        ∃ final, Forest.Runs Petals.machine Petals.machine.priority Petals.initial (f w) final ∧
          Forest.validate Petals.machine Petals.initial (f w).record = some final
~~~

~~~lean
theorem multiplicity_limit : Filter.Tendsto (fun r : Nat => (5:ℝ)^r/4^r) Filter.atTop Filter.atTop
~~~

~~~lean
theorem terminating_execution : Forest.Runs machine machine.priority initial execution doneState
~~~

~~~lean
theorem sibling_share : graph.edges[0]! = (0,1) ∧
    left.2.filter (fun e => right.2.contains e) = [0]
~~~

~~~lean
theorem every_write_safe :
    safeDuring initial (List.replicate 15 0) machine.priority = true ∧
    safeDuring both initial (schedule parent) = true ∧
    safeDuring lastChild both (schedule left) = true ∧
    safeDuring doneState lastChild (schedule right) = true ∧
    acyclic graph doneState = true
~~~

**FLM on the hexagon**

~~~lean
theorem trajectory_masses :
    (Hexagon.main.weightedLeaves.map (fun p => p.2.2)).sum = 1 ∧
    (Hexagon.colorVal.weightedLeaves.map (fun p => p.2.2)).sum = 1
~~~

~~~lean
theorem trajectory_event_probabilities :
    (Hexagon.main.weightedLeaves.map (fun p => p.2.2*Hexagon.reward p.2.1)).sum = 15/4096 ∧
    (Hexagon.colorVal.weightedLeaves.map (fun p => p.2.2*Hexagon.reward p.2.1)).sum = 1/1296
~~~

~~~lean
theorem printed_inequality_fails : colorValTwoCallProb < mainTwoCallProb
~~~

**GKPT and FLM on the octagons**

~~~lean
theorem legal_probe : choices graph.table 10 beforeProbe probe = [0,5,6,7,8,9]
~~~

~~~lean
theorem unique_anchored_octagons (xs : List Nat) (len : xs.length = 5)
    (h : graph.CanonicalListing 0 1 (2::xs)) :
    graph.ids (0::1::2::xs) = T ∨ graph.ids (0::1::2::xs) = D
~~~

~~~lean
theorem prefix_conditioning (flm : Bool) :
    0 < (validatorToPhaseTwo flm).cylinder prefixIndices (fun _ => 1) ∧
    (validatorToPhaseTwo flm).cylinder prefixIndices hit /
      (validatorToPhaseTwo flm).cylinder prefixIndices (fun _ => 1) = conditional flm
~~~

~~~lean
theorem gkpt_conditioned_last_write :
    (1/6 : ℚ) < 8429569/50577408 ∧ 8429569/50577408 ≤
    (validatorToPhaseTwo false).cylinder prefixIndices hit /
      (validatorToPhaseTwo false).cylinder prefixIndices (fun _ => 1)
~~~

~~~lean
theorem flm_conditioned_last_write :
    (1/6 : ℚ) < 131713/790272 ∧ 131713/790272 ≤
    (validatorToPhaseTwo true).cylinder prefixIndices hit /
      (validatorToPhaseTwo true).cylinder prefixIndices (fun _ => 1)
~~~

**Universal counting theorem and corollaries**

~~~lean
theorem deletion_ratio (G : SimpleGraph V) [DecidableRel G.Adj] (L : Sym2 V → Finset C)
    (delta : 2 ≤ G.maxDegree) {b : ℝ} (hb : 1 < b)
    (lists : ∀ e ∈ G.edgeFinset, threshold (G.maxDegree-1 : Nat) (capped G) b ≤ ((L e).card : ℝ))
    (H : Finset (Sym2 V)) (sub : H ⊆ G.edgeFinset) :
    ∀ e ∈ H, (b*(G.maxDegree-1 : Nat))*Z L (H.erase e) ≤ Z L H
~~~

~~~lean
theorem finite_graph_coloring (G : SimpleGraph V) (L : Sym2 V → Finset C)
    (delta : 2 ≤ G.maxDegree) {b : ℝ} (hb : 1 < b)
    (lists : ∀ e ∈ G.edgeFinset,
      2*(G.maxDegree-1 : Nat) + b*(G.maxDegree-1 : Nat) +
      (capped G : ℝ)/(b*(b^2-1)) ≤ ((L e).card : ℝ)) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f
~~~

~~~lean
theorem four_delta (G : SimpleGraph V) (L : Sym2 V → Finset C) (delta : 2 ≤ G.maxDegree)
    (lists : ∀ e ∈ G.edgeFinset, 4*(G.maxDegree-1) ≤ (L e).card) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f
~~~

~~~lean
theorem one_fifth (G : SimpleGraph V) (L : Sym2 V → Finset C) (delta : 2 ≤ G.maxDegree)
    (hm : 5*capped G ≤ G.maxDegree-1)
    (lists : ∀ e ∈ G.edgeFinset, ⌈(1481/420:ℝ)*(G.maxDegree-1 : Nat)⌉₊ ≤ (L e).card) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f
~~~

~~~lean
theorem one_fifth_rounding (d : Nat) (hd : 0 < d) :
    (⌈(1481/420:ℝ)*d⌉₊ : ℝ) < (3527/1000:ℝ)*d+1
~~~

## Axiom output

<details>
<summary>All 102 public theorem reports</summary>

~~~text
'AcyclicIndex.legal_draw_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.hexagon_draw_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.validator_draw_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.star_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.far_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.blocked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.observed_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.square_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.proper_write' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.unbounded_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.unrestricted_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.golden_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.restricted_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.rounded_restricted_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.mem_colorings' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.mask_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.restrict_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.empty_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.prefix_conditioning' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.prefix_anterior' depends on axioms: [propext]
'AcyclicIndex.LastWrite.prefix_ranks' depends on axioms: [propext, Quot.sound]
'AcyclicIndex.LastWrite.strict_anterior' depends on axioms: [propext, Quot.sound]
'AcyclicIndex.LastWrite.gkpt_conditioned_last_write' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.flm_conditioned_last_write' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.finite_graph_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.four_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.one_fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.one_fifth_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.iterated_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.cycle_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Graph.cycles_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Graph.all_four_cycle_tables' depends on axioms: [propext, Quot.sound]
'AcyclicIndex.Graph.enumeration_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Graph.valid_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.agree_on_path' depends on axioms: [propext, Quot.sound]
'AcyclicIndex.Codegree.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.keyed_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.keyed_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.eligible_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.successes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.petals_graph_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.lastWrite_graph_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.sibling_graph_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.hexagon_graph_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Hexagon.geometry' does not depend on any axioms
'AcyclicIndex.Hexagon.totalMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Hexagon.main_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Hexagon.colorVal_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Hexagon.printed_inequality_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Petals.positive_initialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Sibling.positive_initialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.paint_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Forest.Runs.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Petals.positive_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Sibling.positive_execution' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.geometry' does not depend on any axioms
'AcyclicIndex.LastWrite.octagons' does not depend on any axioms
'AcyclicIndex.LastWrite.phaseTwoOctagon' does not depend on any axioms
'AcyclicIndex.LastWrite.prefix_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.prefix_safe' depends on axioms: [propext, Quot.sound]
'AcyclicIndex.LastWrite.legal_probe' depends on axioms: [propext]
'AcyclicIndex.LastWrite.dispatch' depends on axioms: [propext]
'AcyclicIndex.LastWrite.gkpt_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.LastWrite.flm_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.circuit_length' depends on axioms: [propext]
'AcyclicIndex.cycle_ids_length' depends on axioms: [propext]
'AcyclicIndex.LastWrite.unique_anchored_octagons' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.common_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.forward_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.completion_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.completion_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Petals.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Petals.geometry' does not depend on any axioms
'AcyclicIndex.KLS.Petals.initialization' depends on axioms: [propext]
'AcyclicIndex.KLS.Petals.five_choices' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Tree.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Tree.mean_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Tree.mean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Tree.uniform_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.links_length' depends on axioms: [propext]
'AcyclicIndex.Codegree.alternating_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.completion_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.long_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Sibling.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Sibling.geometry' does not depend on any axioms
'AcyclicIndex.KLS.Sibling.initialization' depends on axioms: [propext]
'AcyclicIndex.KLS.Sibling.terminating_execution' depends on axioms: [propext]
'AcyclicIndex.KLS.Sibling.sibling_share' depends on axioms: [propext]
'AcyclicIndex.Tree.weightedLeaves_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Tree.total_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.deletion_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.Codegree.acyclic_list_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.multiplicity_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.number_of_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.KLS.Forest.record_inputs' depends on axioms: [propext]
'AcyclicIndex.KLS.Sibling.every_write_safe' depends on axioms: [propext]
'AcyclicIndex.FLM.seed_policies' does not depend on any axioms
'AcyclicIndex.FLM.repeated_input' depends on axioms: [propext]
'AcyclicIndex.FLM.trajectory_masses' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.FLM.trajectory_event_probabilities' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.writes_preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'AcyclicIndex.path_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

</details>
