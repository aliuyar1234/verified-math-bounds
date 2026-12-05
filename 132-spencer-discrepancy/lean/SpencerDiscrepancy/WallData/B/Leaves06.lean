import SpencerDiscrepancy.WallData.B.Nodes06
import SpencerDiscrepancy.WallData.B.Nodes07

/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem leaf48 : ∀ x ∈ Set.Icc ((999/2000) : ℝ) (259/500),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node48.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node49.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf49 : ∀ x ∈ Set.Icc ((259/500) : ℝ) (1073/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node49.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node50.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf50 : ∀ x ∈ Set.Icc ((1073/2000) : ℝ) (111/200),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node50.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node51.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf51 : ∀ x ∈ Set.Icc ((111/200) : ℝ) (1147/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node51.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node52.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf52 : ∀ x ∈ Set.Icc ((1147/2000) : ℝ) (74/125),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node52.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node53.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf53 : ∀ x ∈ Set.Icc ((74/125) : ℝ) (481/800),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node53.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node54.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf54 : ∀ x ∈ Set.Icc ((481/800) : ℝ) (1221/2000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node54.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node55.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

theorem leaf55 : ∀ x ∈ Set.Icc ((1221/2000) : ℝ) (2479/4000),
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  intro x hx
  apply heat_interval validB _ (Heat.curvatureB (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node55.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm]
  · apply node56.trans
    norm_num [Heat.termsB,Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]

end SpencerDiscrepancy.WallData.B
