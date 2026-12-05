# Lean verification of the four-dimensional covering bound

**Verified on 4 December 2026.** Every compact convex set in `Fin 4 → ℝ` with nonempty interior admits both of the following covers. The theorem statements use Mathlib's `IsCompact`, `Convex ℝ`, `interior`, and `frontier` directly. [Headline proofs](lean/Hadwiger.lean)

| Theorem | Conclusion |
|---|---|
| `hadwiger_four_homothet_le_92` | There is a common real scale strictly between zero and one and a family of 92 translated copies at that scale whose union contains the body. |
| `hadwiger_four_illumination_le_92` | There are 92 nonzero directions. Each boundary point enters the interior after a positive step in at least one of them. |

The formal proof constructs an extreme maximum-determinant frame, obtains four full coordinate chords, and proves that opposite facet normals cannot both be interior normals. For up to three exceptional facets it uses 89 strict boxes. For four exceptional facets it illuminates four caps and uses 88 scaled boxes. Both certificates cover all real points of all 24 closed square faces, including their seams. Regenerating the partitions from the Round 2 box data reproduced both Lean files byte-for-byte. [Frame and normal cones](lean/Hadwiger/FrameConsequences.lean) · [Strict certificate](lean/Hadwiger/StrictBoxes.lean) · [Quarter-grid certificate](lean/Hadwiger/QuarterBoxes.lean) · [Cap and facet proofs](lean/Hadwiger/Bound.lean)

## Verification

Lean 4.34.0 and Mathlib v4.34.0 at `5ed2965256430c3649e86755f9576b54eca72435`.

| Command run from `lean/` | Result |
|---|---|
| `~/.elan/bin/lake build` | Exit 0, 3,551 jobs, zero warnings. [Build log](.lean-cache/verified-build.log) |
| `~/.elan/bin/lake env lean Verify.lean` | Exit 0. All 25 listed theorems have exactly the three standard axioms shown below. [Audit declarations](lean/Verify.lean) · [Full output](.lean-cache/axioms.log) |
| `~/.elan/bin/lake env leanchecker --verbose Hadwiger` | Exit 0. Replayed the headline module and 19 supporting modules. [Kernel log](.lean-cache/core-kernel.log) |
| `~/.elan/bin/lake env leanchecker --verbose Hadwiger.HigherDimCerts Verify` | Exit 0. Replayed the two remaining modules. Together the logs account for all 22 project modules. [Kernel log](.lean-cache/verify-kernel.log) |

```text
'hadwiger_four_homothet_le_92' depends on axioms: [propext, Classical.choice, Quot.sound]
'hadwiger_four_illumination_le_92' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A recursive byte scan of all 31 files under `lean/`, including hidden files, returned zero matches for the seven prohibited strings. Lake keeps third-party packages and compiled output in the sibling `.lean-cache/` directory.

## Higher-dimensional certificates

`Hadwiger.cylinder_count_six` and `Hadwiger.cylinder_count_seven` evaluate the paired-cylinder formula to **724** and **2,182** from the Lebesgue volumes of Euclidean unit balls. The geometric packing and projection inequalities needed to turn these evaluations into illumination bounds, and the other higher-dimensional records, remain unformalized. [Numeric proofs](lean/Hadwiger/HigherDimCerts.lean)
