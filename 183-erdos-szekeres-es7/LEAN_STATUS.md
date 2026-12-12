# Track 183 · Convex heptagons

**Lean 4.35.0 proves ES(7) ≤ 72.** The proof takes any finite set of at least 72 points in the real plane with no three collinear and produces a subset of seven in convex position. Independent kernel replay passed for all 233 project modules.

[Theorem and expanded statement](lean/ES7/Encoded.lean#L63) · [Definitions](lean/ES7/Plane.lean#L18) · [Reproduction instructions](lean/README.md)

```lean
theorem ES7.convex_seven_of_72 (S : Finset (ℝ × ℝ)) (size : 72 ≤ S.card)
    (gp : ES7.GeneralPosition S) : ES7.HasHeptagon S

theorem ES7.erdos_szekeres_seven (S : Finset (ℝ × ℝ)) (size : 72 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ))
```

[Verify.lean](lean/Verify.lean) reports exactly `[propext, Classical.choice, Quot.sound]` for both statements. It audited **5,042,269** project declarations, including 21 refutations.

| Check in `lean/` with `LEAN_NUM_THREADS=3` | Exit | Result |
|---|---:|---|
| `lake build` | 0 | 1,636 jobs, zero warnings |
| `lake env lean Verify.lean` | 0 | Both statements and dependency checks passed |
| `scripts/replay-cases` | 0 | All 161 certificate and compiler modules replayed |
| `lake env leanchecker -v ES7 Verify` | 0 | All 233 modules replayed in 55 min 23 s |
| `rg` for all 11 prohibited tokens, excluding only `.lake/` | 1 | No matches |
| `python3 -B scripts/inventory.py` | 0 | All proof plans, indexes and hashes matched |

There are **233 Lean files and 8,958 lines**, excluding dependencies and build products. Lean and Mathlib are pinned to v4.35.0. The replay log matched the source inventory exactly. Source hashes and compiled module timestamps remained unchanged throughout replay.

## Scope of the proof

[Transfer](lean/ES7/Transfer.lean) bounds a hypothetical counterexample by one distinguished point, 46 retained points and 24 rejected points, for a total of 71. [Saturated](lean/ES7/Saturated.lean) proves the last-point claim used for F3 and J1 directly. The conclusion uses Mathlib’s `ConvexIndependent` in the original real plane.

The main theorem uses T24, H12, K10, F3–F11 and J1–J9. Lean checks the geometry for **1,179,825 retained clauses** and the proofs of **3,750,501 derived clauses**. The generators supply proof instructions. The kernel checks the resulting terms against the same input conjunctions used in the contradictions.

The remaining 42 streams concern separate claims. Both supplied external checkers passed all 63 streams, covering 8,306,767 derived clauses, and the corruption controls passed. Those external checks are separate from the Lean proof.
