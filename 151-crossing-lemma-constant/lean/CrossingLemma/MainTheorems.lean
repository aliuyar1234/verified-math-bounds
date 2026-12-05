import CrossingLemma.FourPlane
import CrossingLemma.Hexagon
import CrossingLemma.FivePlane
namespace CrossingLemma

/-- The drawing data used in the full-stack rows. The published-only rows
below take their own, smaller argument lists. -/
structure StructuralInputs (S : DrawingClass) where
  drawings : DrawingSemantics S
  sparse : SparseGeometry drawings
  five : ∀ {n m X} (d : S n m X), 3 ≤ n → let P := drawings.presentation d
    ∀ ys : List Nat, ys.Nodup → (∀ e ∈ ys, e ∈ P.edges) →
      (∀ e ∈ ys, (ys.filter (P.crosses e)).length ≤ 5) → FivePlane.BFKPHBlockHypothesis true (23/80) (1/5) 0 n ys.length (numberX P.crosses ys)

private theorem full_cap {S} (H : StructuralInputs S) : H.drawings.FiveCap (160/23) := by
  intro n m X d
  dsimp only
  intro ys nd mem five
  let P := H.drawings.presentation d
  have vn : (P.dimension : Q) = n := H.drawings.vertexCount d
  by_cases large : 3 ≤ n
  · have := simple_5_planar_160_23 (H.five d large ys nd mem five); grind
  · have small : P.dimension ≤ 2 := by
      by_cases h : 3 ≤ P.dimension
      · have rr : (3 : Q) ≤ P.dimension := by exact_mod_cast h
        grind
      · omega
    have h := Rat.natCast_le_natCast.mpr (small_order_edges P ys nd mem small)
    have nn : (0 : Q) ≤ P.dimension := by exact_mod_cast Nat.zero_le _
    grind

private theorem seed_low {S} (H : StructuralInputs S) :
    Valid S (markedLine prttSeed (160/23) (47/50)) :=
  H.drawings.marked (structural_seed (sparse_input H.drawings H.sparse)) (full_cap H)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cr_ge_inv_26_99_at_734 {S} (H : StructuralInputs S) :
    CubicClaim S (734/100) (2699/100) :=
  anchored_rule H.drawings.sampling (seed_low H) (by decide +kernel) (Rat.le_refl (a := 734/100)) (by decide +kernel)

theorem cr_ge_inv_26_98_at_7369 {S} (H : StructuralInputs S) :
    CubicClaim S (7369/1000) (2698/100) :=
  anchored_rule H.drawings.sampling (seed_low H) (by decide +kernel) (Rat.le_refl (a := 7369/1000)) (by decide +kernel)

theorem cr_ge_inv_26_96_at_757 {S} (H : StructuralInputs S) :
    CubicClaim S (757/100) (2696/100) := by
  have seed : Valid S (markedLine prttSeed (160/23) (11/12)) := H.drawings.marked (p := 11/12) (structural_seed (sparse_input H.drawings H.sparse)) (full_cap H)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := (757/100)) (D := 2696/100) H.drawings.sampling seed (by decide +kernel) h hn hd

private theorem full_seed {S} (H : StructuralInputs S) : Valid S markedSeed :=
  H.drawings.marked (structural_seed (sparse_input H.drawings H.sparse)) (full_cap H)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem boosted_seed {S} (H : StructuralInputs S) :
    Valid S strongSeed :=
  H.drawings.marked (lattice_rule H.drawings.eligible (structural_seed (sparse_input H.drawings H.sparse))) (full_cap H)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cr_ge_inv_26_584_at_20 {S} (H : StructuralInputs S) :
    CubicClaim S 20 (26584/1000) := by
  have line : Valid S (certifiedLine markedSeed (2/5) 6 27) := ordering_rule (p := 2/5) (t := 6) (k := 27) H.drawings.ordering (full_seed H) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 20) (D := 26584/1000) H.drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_432_at_78 {S} (H : StructuralInputs S) :
    CubicClaim S 78 (26432/1000) := by
  have line : Valid S (certifiedLine markedSeed (1/10) 6 450) := ordering_rule (p := 1/10) (t := 6) (k := 450) H.drawings.ordering (full_seed H) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 78) (D := 26432/1000) H.drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_4212_at_309 {S} (H : StructuralInputs S) :
    CubicClaim S 309 (264212/10000) := by
  have line : Valid S (certifiedLine markedSeed (1/40) 6 7200) := ordering_rule (p := 1/40) (t := 6) (k := 7200) H.drawings.ordering (full_seed H) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 309) (D := 264212/10000) H.drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_4199_at_463 {S} (H : StructuralInputs S) :
    CubicClaim S 463 (264199/10000) := by
  have line : Valid S (certifiedLine strongSeed (1/60) 6 16222) := ordering_rule (p := 1/60) (t := 6) (k := 16222) H.drawings.ordering (boosted_seed H) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 463) (D := 264199/10000) H.drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_41971_at_772 {S} (H : StructuralInputs S) :
    CubicClaim S 772 (2641971/100000) := by
  have line : Valid S (certifiedLine strongSeed (1/100) 6 45060) := ordering_rule (p := 1/100) (t := 6) (k := 45060) H.drawings.ordering (boosted_seed H) (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 772) (D := 2641971/100000) H.drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_908_at_18 {S} (drawings : DrawingSemantics S)
    (published : Valid S publishedSeed) : CubicClaim S 18 (26908/1000) := by
  have line : Valid S (certifiedLine publishedSeed (2/5) 5 22) := ordering_rule (p := 2/5) (t := 5) (k := 22) drawings.ordering published (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 18) (D := 26908/1000) drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_692_at_71 {S} (drawings : DrawingSemantics S)
    (published : Valid S publishedSeed) : CubicClaim S 71 (26692/1000) := by
  have line : Valid S (certifiedLine publishedSeed (1/10) 5 366) := ordering_rule (p := 1/10) (t := 5) (k := 366) drawings.ordering published (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 71) (D := 26692/1000) drawings.sampling line (by decide +kernel) h hn hd

theorem cr_ge_inv_26_575_at_194 {S} (drawings : DrawingSemantics S)
    (published : Valid S publishedSeed) (seven : drawings.FiveCap 7) :
    CubicClaim S 194 (26575/1000) := by
  have seed : Valid S publishedMarked := drawings.marked published seven (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have line : Valid S (certifiedLine publishedMarked (1/25) 6 2830) := ordering_rule (p := 1/25) (t := 6) (k := 2830) drawings.ordering seed (by decide +kernel)
  intro n m X h hn hd
  exact optimized_rule (d := 194) (D := 26575/1000) drawings.sampling line (by decide +kernel) h hn hd
end CrossingLemma
