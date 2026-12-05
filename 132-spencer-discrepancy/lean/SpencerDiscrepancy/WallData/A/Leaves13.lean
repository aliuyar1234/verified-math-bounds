import SpencerDiscrepancy.WallData.A.Nodes13
import SpencerDiscrepancy.WallData.A.Nodes14

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf104 : ∀ x ∈ Set.Icc ((2849/2000) : ℝ) (1443/1000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node104.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node105.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf105 : ∀ x ∈ Set.Icc ((1443/1000) : ℝ) (5809/4000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node105.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node106.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf106 : ∀ x ∈ Set.Icc ((5809/4000) : ℝ) (2923/2000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node106.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node107.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf107 : ∀ x ∈ Set.Icc ((2923/2000) : ℝ) (11729/8000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node107.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node108.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf108 : ∀ x ∈ Set.Icc ((11729/8000) : ℝ) (5883/4000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node108.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node109.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf109 : ∀ x ∈ Set.Icc ((5883/4000) : ℝ) (23569/16000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node109.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node110.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf110 : ∀ x ∈ Set.Icc ((23569/16000) : ℝ) (11803/8000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node110.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node111.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf111 : ∀ x ∈ Set.Icc ((11803/8000) : ℝ) (23643/16000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node111.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node112.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.A
