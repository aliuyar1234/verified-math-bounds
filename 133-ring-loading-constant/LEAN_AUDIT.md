# Track 133 Lean verification

Lean formalizes the signing bound `C₉₅ ≤ 5/4` and the simultaneous edge bound for cycle routing. All demand shares are arbitrary real numbers. The proof covers empty demand lists, zero demand caps, coincident step choices and shared endpoints of different demands.

## Results

| Declaration | Guarantee |
| --- | --- |
| `ring_loading_constant_le_five_fourths` | Every normalized instance has a signing with discrepancy at most 5/4 at every cut. |
| `ring_loading_instance_bound` | At most one demand strictly between the two thresholds gives discrepancy at most (1 + h)D. |
| `ring_loading_unsplittable_bound` | A single choice of routes increases each edge load by at most 5D/4 relative to the given split routing. |
| `ring_loading_peak_bound` | Taking the maximum edge load gives the same additive bound, including for an optimal split routing. |
| `ring_loading_half_or_one_le_nine_eighths`, `ring_loading_half_or_full_scaled` | If every size is at most half the cap or equal to the cap, and a half-size demand occurs, the bounds are 9/8 and 9D/8 respectively. |
| `ring_loading_three_sizes_le_one`, `ring_loading_three_sizes_scaled` | For sizes zero, half or full, the bounds are 1 and D respectively. These cover instances with no half-size demand. |

## Module map

All paths below are relative to `lean/`.

| File | Proof content |
| --- | --- |
| `RingLoading/Walk.lean` | Strip walks and the existence of greedy walks from prescribed starts or ends. |
| `RingLoading/Order.lean` | Order changes of separated walks and the count of large upward steps. |
| `RingLoading/Chain.lean` | The parity contradiction along an arbitrarily fine subdivision of the anchor interval. |
| `RingLoading/Path.lean` | Cut sums, conversion from paths to signings, and attainment of the minimum over finitely many signings. |
| `RingLoading/Splice.lean` | Splice estimate, whole-sequence construction, and choice of a reserved final increment. |
| `RingLoading/Instance.lean` | Signed rotation, one exceptional demand, and scaling to a nonnegative cap. |
| `RingLoading/Sheets.lean` | Lifting a quotient signing through two sheets and reaching opposite final and initial sheets. |
| `RingLoading/Intervals.lean` | A crossing family's contribution on an edge is a signed prefix or suffix sum. |
| `RingLoading/Uncross.lean` | Two noncrossing residual demands can be adjusted along disjoint arcs. The number of split demands strictly decreases. |
| `RingLoading/Cycle.lean` | Sorting the residual family, restoring the fixed demands, and translating intervals to clockwise and counterclockwise arcs. |
| `RingLoading/Verify.lean` | Public theorem statements, peak-load corollary and axiom reports. |
| `RingLoading.lean` | Library entry point. |

The chain anchors each backward walk at the reflected first endpoint of its mesh segment. This bounds the anchor error by one full mesh length. The mesh can be arbitrarily fine, and the finite minimum gives the exact closed bound. For an ordered pair `(P, Q)`, the splice follows `Q` first and `P` second.

The sheet proof lifts an already certified quotient signing. The allowed sheet transitions depend only on the chosen increment. Opposite endpoint sheets change each centered cut value by exactly +1/2 or −1/2 in normalized units. This gives both half-width bounds directly from the quotient signing.

Edge `e` joins vertex `e` to its cyclic successor. The clockwise arc starts at `s` and stops before the edge leaving `t`. A true routing bit sends the full demand clockwise. Demand nonnegativity follows from the two nonnegative shares and their sum equation.

## Frozen statements

The following statements are copied directly from the verified source.

```lean
def partialSum {m : ℕ} (z : Fin m → ℝ) (k : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < (k : ℕ) then z i else 0

theorem ring_loading_constant_le_five_fourths
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (5 / 4 : ℝ)

theorem ring_loading_instance_bound
    (m : ℕ) (D h : ℝ) (hD : 0 ≤ D) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 4)
    (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ D)
    (hexcept : ∀ i j : Fin m, i ≠ j →
      (u i + v i ≤ 2 * h * D ∨ (1 - 2 * h) * D ≤ u i + v i) ∨
      (u j + v j ≤ 2 * h * D ∨ (1 - 2 * h) * D ≤ u j + v j)) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (1 + h) * D

theorem ring_loading_half_or_one_le_nine_eighths
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i + v i ≤ 1 / 2 ∨ u i + v i = 1)
    (hhalf : ∃ i, u i + v i = 1 / 2) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (9 / 8 : ℝ)

theorem ring_loading_unsplittable_bound
    (N K : ℕ) (_hN : 2 ≤ N) (s t : Fin K → Fin N) (hne : ∀ i, s i ≠ t i)
    (d a b : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∀ i, a i + b i = d i) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ i, d i ≤ D) :
    ∃ c : Fin K → Bool, ∀ e : Fin N,
      unsplittableLoad s t d c e ≤ splitLoad s t a b e + (5 / 4 : ℝ) * D
```

## Verification environment and timings

Verified on 4 December 2026 on macOS arm64. Lean 4.34.0 reports commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. Mathlib v4.34.0 is pinned at `5ed2965256430c3649e86755f9576b54eca72435`. The manuscript used for this formalization has SHA-256 `4ee2d39c77b3dd9151019ab97c68496671849a644d9e30a01d705acb0be9a58c`.

The dependency directory was copied with APFS copy-on-write cloning into this project's own `.lake/packages`. The build log lists all twelve local Lean modules as compiled targets and zero Mathlib modules as compiled targets. Lake reported zero warnings.

| Command run from `lean/` | Exit code | Wall time |
| --- | ---: | ---: |
| `~/.elan/bin/lake build` with all twelve local modules compiled | 0 | 257.03 s |
| `~/.elan/bin/lake build` with local build outputs cached | 0 | 4.79 s |
| `~/.elan/bin/lake env leanchecker RingLoading.Verify` | 0 | 25.37 s |
| `~/.elan/bin/lake env leanchecker RingLoading` | 0 | 26.86 s |

The first checker invocation replayed the declarations in the public theorem module. The second replayed the root library and its modules under the `RingLoading` prefix. Both checker invocations finished with empty standard output and standard error.

## Axiom reports

All eight theorem declarations in `Verify.lean` have matching `#print axioms` commands. Lean produced the following output.

```text
'ring_loading_constant_le_five_fourths' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_instance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_half_or_one_le_nine_eighths' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_three_sizes_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_half_or_full_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_three_sizes_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_unsplittable_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ring_loading_peak_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source scan

The following command checked all twelve project Lean source files, including comments. Exit status 1 from `rg` means zero matches. The word boundaries allow the required identifier `partialSum` and the standard `#print axioms` command.

```sh
rg -n --hidden --no-ignore -g '*.lean' -g '!.lake/**' \
  '\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|partial|native_decide)\b|Lean\.(ofReduceBool|trustCompiler)\b' .
```
