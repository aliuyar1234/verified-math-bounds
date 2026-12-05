import SpencerDiscrepancy.WallData.B.Nodes05
import SpencerDiscrepancy.WallData.B.Nodes06

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf40 : ∀ x ∈ Set.Icc ((703/2000) : ℝ) (37/100),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node40.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node41.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf41 : ∀ x ∈ Set.Icc ((37/100) : ℝ) (777/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node41.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node42.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf42 : ∀ x ∈ Set.Icc ((777/2000) : ℝ) (407/1000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node42.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node43.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf43 : ∀ x ∈ Set.Icc ((407/1000) : ℝ) (851/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node43.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node44.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf44 : ∀ x ∈ Set.Icc ((851/2000) : ℝ) (111/250),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node44.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node45.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf45 : ∀ x ∈ Set.Icc ((111/250) : ℝ) (37/80),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node45.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node46.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf46 : ∀ x ∈ Set.Icc ((37/80) : ℝ) (481/1000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node46.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node47.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf47 : ∀ x ∈ Set.Icc ((481/1000) : ℝ) (999/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node47.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node48.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.B
