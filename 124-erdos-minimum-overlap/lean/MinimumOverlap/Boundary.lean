import MinimumOverlap.Lift
import MinimumOverlap.Literal

open MeasureTheory Set
namespace MinimumOverlap

/-- The asserted comparison used by a lift with the global complement already
fails for four cells, for every choice of integer shift. -/
theorem literal_lift_fails :
    let A : Finset ℤ := {1,4}
    let B : Finset ℤ := {2,3}
    ∀ k : ℤ, (overlap A B k : ℝ) / 2 <
      ∫ x, step 2 A x * (1-step 2 A (x+3)) := by
  dsimp only
  intro k
  have hs : ({1,4} : Finset ℤ) ⊆ Finset.Icc 1 (2 * ((2 : ℕ) : ℤ)) := by decide
  rw [literal_shift_three _ (support_step (by decide) hs), integral_step (by decide)]
  have hc : ({1,4} : Finset ℤ).card = 2 := by decide
  rw [hc]
  have hk : (overlap {1,4} {2,3} k : ℝ) ≤ 1 := by exact_mod_cast four_cells k
  norm_num
  linarith

/-- The guarded overlap of this same board reaches its exact peak at one half. -/
theorem four_cells_corrected_peak :
    let A : Finset ℤ := {1,4}
    let C := fun t : ℝ => ∫ x, step 2 A x *
      (Icc (0 : ℝ) 2).indicator (fun y => 1-step 2 A y) (x+t)
    (∀ t, C t ≤ 1/2) ∧ C (1/2) = 1/2 := by
  dsimp only
  have hc : Finset.Icc 1 (2 * ((2 : ℕ) : ℤ)) \ ({1,4} : Finset ℤ) = {2,3} := by decide
  simp_rw [closed_complement_integral (n := 2) (by decide), hc]
  constructor
  · intro t
    let j := ⌊(2:ℝ)*t⌋
    have hl : (j:ℝ) ≤ 2*t := Int.floor_le _
    have hu : 2*t ≤ (j:ℝ)+1 := (Int.lt_floor_add_one _).le
    rw [interpolate (n := 2) (by decide) _ _ _ j (by exact_mod_cast hl) (by exact_mod_cast hu)]
    have hj : (overlap {1,4} {2,3} j : ℝ) ≤ 1 := by exact_mod_cast four_cells j
    have hj' : (overlap {1,4} {2,3} (j+1) : ℝ) ≤ 1 := by exact_mod_cast four_cells (j+1)
    norm_num
    nlinarith [mul_nonneg (show 0 ≤ 1-(2*t-j) by linarith) (sub_nonneg.mpr hj),
      mul_nonneg (show 0 ≤ 2*t-j by linarith) (sub_nonneg.mpr hj')]
  · rw [interpolate (n := 2) (by decide) _ _ _ 1 (by norm_num) (by norm_num)]
    have hh : overlap {1,4} {2,3} 1 = 1 := by decide
    norm_num [hh]

end MinimumOverlap
