import SpencerDiscrepancy.WallData.A.Nodes16
import SpencerDiscrepancy.WallData.A.Nodes17

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf128 : ∀ x ∈ Set.Icc ((407/250) : ℝ) (851/500),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node128.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node129.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf129 : ∀ x ∈ Set.Icc ((851/500) : ℝ) (222/125),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node129.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node130.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf130 : ∀ x ∈ Set.Icc ((222/125) : ℝ) (481/250),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node130.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node131.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf131 : ∀ x ∈ Set.Icc ((481/250) : ℝ) (259/125),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node131.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node132.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf132 : ∀ x ∈ Set.Icc ((259/125) : ℝ) (111/50),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node132.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node133.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf133 : ∀ x ∈ Set.Icc ((111/50) : ℝ) (1147/500),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node133.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node134.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf134 : ∀ x ∈ Set.Icc ((1147/500) : ℝ) (2331/1000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node134.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node135.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf135 : ∀ x ∈ Set.Icc ((2331/1000) : ℝ) (4699/2000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node135.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node136.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.A
