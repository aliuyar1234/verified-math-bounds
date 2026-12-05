import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MeasureTheory Metric Real
open scoped Nat

namespace Hadwiger

/-- Ordinary Euclidean unit ball volume. -/
noncomputable def ballVolume (n : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The even integer on the right hand side of the paired cylinder estimate. -/
noncomputable def cylinderCount (n : ℕ) : ℤ :=
  2 * ⌊((3 : ℝ)^n + 1 - 4 * (ballVolume (n-1) / ballVolume n))/2⌋

private theorem ball_five : ballVolume 5 = Real.pi^2 * 8 / 15 := by
  unfold ballVolume
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp)]
  norm_num [Nat.doubleFactorial,ENNReal.toReal_ofReal,Real.pi_pos.le]
  positivity

private theorem ball_six : ballVolume 6 = Real.pi^3 / 6 := by
  unfold ballVolume
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal,Real.pi_pos.le]
  positivity

private theorem ball_seven : ballVolume 7 = Real.pi^3 * 16 / 105 := by
  unfold ballVolume
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp)]
  norm_num [Nat.doubleFactorial,ENNReal.toReal_ofReal,Real.pi_pos.le]
  positivity

theorem cylinder_count_six : cylinderCount 6 = 724 := by
  have ratio : ballVolume 5 / ballVolume 6 = 16/(5*Real.pi) := by
    rw [ball_five,ball_six]
    field_simp [Real.pi_ne_zero]
    all_goals ring
  have h₁ : 1 < 16/(5*Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have h₂ : 16/(5*Real.pi) ≤ 3/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  unfold cylinderCount
  rw [show 6-1 = 5 by decide,ratio]
  have h : ⌊((3 : ℝ)^6+1-4*(16/(5*Real.pi)))/2⌋ = 362 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith
  rw [h]
  decide

theorem cylinder_count_seven : cylinderCount 7 = 2182 := by
  have ratio : ballVolume 6 / ballVolume 7 = 35/32 := by
    rw [ball_six,ball_seven]
    field_simp [Real.pi_ne_zero]
    all_goals ring
  unfold cylinderCount
  rw [show 7-1 = 6 by decide,ratio]
  norm_num

end Hadwiger
