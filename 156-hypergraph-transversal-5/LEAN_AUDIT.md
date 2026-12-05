# Track 156 Lean audit

The elementary five-uniform theorem is proved from the definitions for every finite indexed hypergraph whose edges have at least five vertices. Its graph consequence holds for every finite simple graph of minimum degree at least five. Both proofs have zero external mathematical hypotheses.

| Result | Hypergraph inequality | Graph inequality | Published comparison for the balanced coefficient |
|---|---|---|---|
| Elementary five | 1425τ ≤ 369n + 176m | 285γₜ ≤ 109n | 109/285 < 17/44 |
| Five, given `Deg4BaseFive` | 92625τ ≤ 23373n + 11542m | 18525γₜ ≤ 6983n | 6983/18525 < 2453/6500 |
| Six, given `Deg4BaseSix` | 1012662τ ≤ 226387n + 112325m | 168777γₜ ≤ 56452n | 56452/168777 < 946/2821 |

Here τ and γₜ are the minimum transversal and total domination sizes. The number m counts indexed edges, so a repeated edge counts each time it appears. In every row Lean proves the existence of a duplicate-free transversal or total dominating set T. The three strict numerical comparisons are kernel theorems. Publication priority is a literature question outside the formal statements.

## Published inputs

`degree` counts edge occurrences containing the vertex. `potential` sums an integer weight at each vertex over all of `Fin n`. The two base propositions quantify over all uniform hypergraphs of maximum degree at most four and assert the existence of a duplicate-free transversal with the indicated potential bound. [Definitions](lean/HypergraphTransversal/Defs.lean)

- **Five.** The denominator is 6,825 and the degree-zero through degree-four numerators are `[0, 1365, 1755, 2100, 2366]`. The theorem `ehy_named_implies_deg4_base` derives this base from the authors’ connected-simple independence inequality outside the forbidden isomorphism class. Lean complements the independent set, handles the eight-vertex exception, sums over components, removes isolates, and transfers the bound from deduplicated edges back to the indexed input. The alternative `ehy2016_implies_deg4_base` uses uniqueness of the exceptional isomorphism class. The explicit example violates the published independence inequality and has transversal number two, receiving exactly 1/5 + 7·9/35 = 2. [Lean derivation](lean/HypergraphTransversal/FiveBase.lean) · [Published abstract and coefficients](https://pure.uj.ac.za/en/publications/independence-in-5-uniform-hypergraphs/)
- **Six.** The denominator is 252 and the numerators are `[0, 45, 56, 64, 72]`. The theorem `deg4BaseSix_of_henningYeo2025` derives the base from Theorem 2 in the form 28τ ≤ 4n + 6m + 2sb + sb¹. Lean counts vertex-disjoint special blocks, relates a single attachment to deletion of one indexed edge, and proves 9sb¹ ≤ 2n₂ + n₃. A special component has nine vertices of degree two and transversal number two, receiving 9·2/9 = 2. [Lean derivation](lean/HypergraphTransversal/SixBase.lean) · [Block counts](lean/HypergraphTransversal/SixPacking.lean) · [Published Theorem 2](https://findresearcher.sdu.dk/ws/portalfiles/portal/292254822/1-s2.0-S0195669825000897-main.pdf#page=4)

The two published theorems enter as explicit propositions. Lean verifies the implications from those propositions to the stated results. The elementary proof starts with the multigraph matching lemma proved in this project.

## Proof coverage

1. **Elementary base.** Lean pairs the two indexed hyperedges through each degree-two vertex. In the resulting loopless multigraph it proves that the number of edges is at most seven times the maximum matching size. It also proves τ+ν=m for the construction. Selecting a degree-three vertex then pays for itself by deleting its twelve other incidences. [Matching](lean/HypergraphTransversal/Matching.lean) · [Matching identity](lean/HypergraphTransversal/MatchingDuality.lean) · [Degree two](lean/HypergraphTransversal/DegreeTwo.lean) · [Degree three](lean/HypergraphTransversal/Elementary.lean)
2. **Lifting.** The degree-induction theorem dispatches the repeated-neighbor, independent-set, and clique cases. It accounts for multiple incidences at a single outside vertex. The clique argument derives the trace constraints from the actual indexed edges, bounds repeated pairs, chooses a source trace, and finishes with a proved greedy transversal. The resulting transversal extends over the residual hypergraph. [Lifting theorem](lean/HypergraphTransversal/Lifting.lean) · [Packing](lean/HypergraphTransversal/Packing.lean) · [Clique cover](lean/HypergraphTransversal/CliqueCover.lean) · [Greedy finisher](lean/HypergraphTransversal/Greedy.lean)
3. **All finite inputs.** A high-degree step removes one available vertex and all incident indexed edges. Taking the first k vertices in each edge extends the result to all minimum edge sizes. The open-neighborhood hypergraph has exactly one edge per graph vertex. Hitting every such edge is equivalent to total domination, including for vertices in the dominating set. [Reductions](lean/HypergraphTransversal/Reduction.lean)
4. **Lower bounds.** The cyclic examples on 11 and 13 vertices both have transversal number four. A verified bounded search proves the lower half of each equality and an explicit four-vertex transversal supplies the upper half. This forces balanced upper coefficients to be at least 4/11 and 4/13, respectively. The two incidence graphs have orders 22 and 26 and total domination number eight. [Examples](lean/HypergraphTransversal/Examples.lean) · [Lower-bound corollaries](lean/HypergraphTransversal/Extremal.lean)

## Finite certificates

`Profiles.Row.exhaustive` proves that enumeration is equivalent to the incidence equality, slot budget, and minimum trace size of equation (4). `Row.profiles_nodup` proves that each eligible histogram appears once in its row. `Row.certificate` states the exact length and attained minimum signed surplus over this list. [Enumerator and cover cost](lean/HypergraphTransversal/Profiles.lean) · [No duplicates](lean/HypergraphTransversal/ProfileDistinct.lean) · [Five certificates](lean/HypergraphTransversal/Certificates.lean)

| Weights | `(k,D,t)` | Profiles | Scaled minimum | Exact surplus |
|---|---|---:|---:|---:|
| Elementary five | (5,4,14) | 30 | 9 / 105 | 3/35 |
| Elementary five | (5,5,18) | 58 | 1269 / 1995 | 423/665 |
| Five | (5,5,18) | 58 | 10044 / 18525 | 3348/6175 |
| Six | (6,5,22) | 281 | 2926 / 2961 | 418/423 |
| Six | (6,6,27) | 576 | 12594 / 168777 | 4198/56259 |

The 1,003 row evaluations include the same 58 profiles evaluated with two weight tables. For each profile the optimized proof certifies a sufficient cost by starting with a full-size trace. It then evaluates the original minimum-over-greedy-alternatives formula on an attaining profile for each row. This proves the exact minimum of the original formula with a smaller kernel computation. [Certificate proof](lean/HypergraphTransversal/CertificateCheck.lean) All five minima are strictly positive. Lean separately proves exact payment in equation (1), positivity and monotonicity of the marginal weights, and the final affine coefficient identities. [Arithmetic](lean/HypergraphTransversal/Arithmetic.lean)


## Exact headline signatures

All names below belong to the namespace `HypergraphTransversal`. The library defines `MinSize H k` as `∀ e ∈ H.edges, k ≤ e.length`. Every edge has distinct vertices by the `Hypergraph.nodup` field. [Headline proofs](lean/HypergraphTransversal/Headlines.lean) · [Signature and dependency checks](lean/Verify.lean)

```lean
theorem transversal_ge5_elementary {n : Nat} (H : Hypergraph n) (hm : MinSize H 5) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 1425*T.length ≤ 369*n + 176*H.edges.length

theorem transversal_ge5_record (hBase : Deg4BaseFive) {n : Nat}
    (H : Hypergraph n) (hm : MinSize H 5) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 92625*T.length ≤ 23373*n + 11542*H.edges.length

theorem transversal_ge6_record (hBase : Deg4BaseSix) {n : Nat}
    (H : Hypergraph n) (hm : MinSize H 6) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 1012662*T.length ≤ 226387*n + 112325*H.edges.length

theorem total_domination_deg5_elementary {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 5 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 285*T.length ≤ 109*n

theorem total_domination_deg5_record (hBase : Deg4BaseFive) {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 5 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 18525*T.length ≤ 6983*n

theorem total_domination_deg6_record (hBase : Deg4BaseSix) {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 6 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 168777*T.length ≤ 56452*n
```

## Reproduction

The project uses Lean 4.34.0 for arm64 macOS in this run, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. The Lake manifest has an empty package list. The following commands run from the track directory. [Toolchain pin](lean/lean-toolchain) · [Manifest](lean/lake-manifest.json)

```sh
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Verify.lean
lake env leanchecker HypergraphTransversal
python3 -B ../verify_r1.py
```

To repeat the source scan, run the following command from `lean/`. An empty result and exit status 1 from `rg` mean there are no matches.

```sh
rg --hidden --no-ignore -n -g '*.lean' 'sorry|admit|axiom |native_decide|unsafe|implemented_by|@\[extern\]|ofReduceBool|trustCompiler|partial def' .
```

The report and its Python verifier were read-only inputs. The following SHA-256 digests identify the versions checked.

```text
47a11f80d555e42df4d3f541cd5af1db9ffba3ca5a8027b54afab327b8d0abfc  R1_REPORT.md
1ebc5a6c0602058829ee3b2cff0c3d3ee9c70a63b649c1135cb5123c8827ae47  verify_r1.py
```

## Verification results

A fresh copy of the pinned project started without a `.lake` directory. Its 66 source and configuration files matched the delivered versions by SHA-256 after verification. The following times are elapsed wall time on the shared machine.

| Check | Wall time | Exit | Output |
|---|---:|---:|---|
| Clean `lake build` | 315.90 s | 0 | Build completed successfully (64 jobs). Zero warnings and zero errors. |
| `lake env lean Verify.lean` | 65.19 s | 0 | All six signatures type-checked and all 1,120 library declarations passed the dependency audit. |
| `lake env leanchecker HypergraphTransversal` | 132.37 s | 0 | Empty stdout and stderr. |
| Original `python3 -B ../verify_r1.py` | 6.94 s | 0 | `PASS` after 1,003 certificate evaluations and 13,914 small uniform instances. |
| Forbidden-token scan of all 63 delivered Lean files, including `Verify.lean` | — | 1 | Empty output, zero matches. |

A second run in the delivered directory also passed. Its signature and dependency check took 78.35 s and its `leanchecker` replay took 126.08 s. The library used only the Lean standard distribution. Each of the six headline theorems reported the same three logical axioms. The published mathematical inputs remain visible as theorem arguments.

### Output of the clean signature and dependency check

```text
'HypergraphTransversal.transversal_ge5_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.total_domination_deg5_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.transversal_ge5_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.total_domination_deg5_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.transversal_ge6_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.total_domination_deg6_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.ehy2016_implies_deg4_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.deg4BaseSix_of_henningYeo2025' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.z11_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.z13_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.ehy_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypergraphTransversal.sb_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 1120 declarations, including 845 theorems, in 61 modules. Dependencies: [Quot.sound, Classical.choice, propext]
```
