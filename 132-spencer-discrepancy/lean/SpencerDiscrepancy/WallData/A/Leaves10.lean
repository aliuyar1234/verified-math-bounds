import SpencerDiscrepancy.WallData.A.Nodes10
import SpencerDiscrepancy.WallData.A.Nodes11

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf80 : ∀ x ∈ Set.Icc ((2849/4000) : ℝ) (11433/16000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node80.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node81.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf81 : ∀ x ∈ Set.Icc ((11433/16000) : ℝ) (1147/1600),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node81.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node82.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf82 : ∀ x ∈ Set.Icc ((1147/1600) : ℝ) (1443/2000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node82.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node83.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf83 : ∀ x ∈ Set.Icc ((1443/2000) : ℝ) (5809/8000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node83.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node84.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf84 : ∀ x ∈ Set.Icc ((5809/8000) : ℝ) (2923/4000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node84.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node85.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf85 : ∀ x ∈ Set.Icc ((2923/4000) : ℝ) (37/50),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node85.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node86.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf86 : ∀ x ∈ Set.Icc ((37/50) : ℝ) (2997/4000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node86.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node87.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf87 : ∀ x ∈ Set.Icc ((2997/4000) : ℝ) (1517/2000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node87.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node88.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.A
