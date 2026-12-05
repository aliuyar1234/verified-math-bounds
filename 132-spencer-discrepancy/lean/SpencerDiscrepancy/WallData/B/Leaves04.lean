import SpencerDiscrepancy.WallData.B.Nodes04
import SpencerDiscrepancy.WallData.B.Nodes05

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf32 : ∀ x ∈ Set.Icc ((407/2000) : ℝ) (111/500),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node32.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node33.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf33 : ∀ x ∈ Set.Icc ((111/500) : ℝ) (481/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node33.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node34.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf34 : ∀ x ∈ Set.Icc ((481/2000) : ℝ) (259/1000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node34.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node35.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf35 : ∀ x ∈ Set.Icc ((259/1000) : ℝ) (111/400),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node35.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node36.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf36 : ∀ x ∈ Set.Icc ((111/400) : ℝ) (37/125),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node36.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node37.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf37 : ∀ x ∈ Set.Icc ((37/125) : ℝ) (629/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node37.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node38.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf38 : ∀ x ∈ Set.Icc ((629/2000) : ℝ) (333/1000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node38.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node39.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf39 : ∀ x ∈ Set.Icc ((333/1000) : ℝ) (703/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node39.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node40.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.B
