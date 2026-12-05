import SpencerDiscrepancy.WallData.A.Nodes00
import SpencerDiscrepancy.WallData.A.Nodes01

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf0 : ∀ x ∈ Set.Icc (0 : ℝ) (37/32000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node0.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node1.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf1 : ∀ x ∈ Set.Icc ((37/32000) : ℝ) (37/16000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node1.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node2.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf2 : ∀ x ∈ Set.Icc ((37/16000) : ℝ) (111/32000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node2.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node3.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf3 : ∀ x ∈ Set.Icc ((111/32000) : ℝ) (37/8000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node3.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node4.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf4 : ∀ x ∈ Set.Icc ((37/8000) : ℝ) (111/16000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node4.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node5.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf5 : ∀ x ∈ Set.Icc ((111/16000) : ℝ) (37/4000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node5.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node6.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf6 : ∀ x ∈ Set.Icc ((37/4000) : ℝ) (37/3200),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node6.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node7.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf7 : ∀ x ∈ Set.Icc ((37/3200) : ℝ) (111/8000),
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  intro x hx
  apply heat_interval validA _ (Heat.curvatureA (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node7.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm]
  · apply node8.trans
    norm_num [Heat.termsA,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.A
