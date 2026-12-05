import SpencerDiscrepancy.WallData.A.Nodes12
import SpencerDiscrepancy.WallData.A.Nodes13

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf96 : ∀ x ∈ Set.Icc ((111/100) : ℝ) (148/125),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node96.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node97.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf97 : ∀ x ∈ Set.Icc ((148/125) : ℝ) (629/500),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node97.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node98.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf98 : ∀ x ∈ Set.Icc ((629/500) : ℝ) (259/200),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node98.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node99.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf99 : ∀ x ∈ Set.Icc ((259/200) : ℝ) (333/250),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node99.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node100.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf100 : ∀ x ∈ Set.Icc ((333/250) : ℝ) (1369/1000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node100.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node101.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf101 : ∀ x ∈ Set.Icc ((1369/1000) : ℝ) (111/80),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node101.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node102.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf102 : ∀ x ∈ Set.Icc ((111/80) : ℝ) (703/500),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node102.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node103.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf103 : ∀ x ∈ Set.Icc ((703/500) : ℝ) (2849/2000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node103.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node104.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.A
