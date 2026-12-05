import SpencerDiscrepancy.WallData.B.Nodes08
import SpencerDiscrepancy.WallData.B.Nodes09

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf64 : ∀ x ∈ Set.Icc ((2701/4000) : ℝ) (5439/8000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node64.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node65.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf65 : ∀ x ∈ Set.Icc ((5439/8000) : ℝ) (2183/3200),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node65.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node66.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf66 : ∀ x ∈ Set.Icc ((2183/3200) : ℝ) (1369/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node66.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node67.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf67 : ∀ x ∈ Set.Icc ((1369/2000) : ℝ) (10989/16000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node67.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node68.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf68 : ∀ x ∈ Set.Icc ((10989/16000) : ℝ) (5513/8000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node68.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node69.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf69 : ∀ x ∈ Set.Icc ((5513/8000) : ℝ) (11063/16000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node69.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node70.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf70 : ∀ x ∈ Set.Icc ((11063/16000) : ℝ) (111/160),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node70.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node71.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf71 : ∀ x ∈ Set.Icc ((111/160) : ℝ) (11137/16000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node71.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node72.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.B
