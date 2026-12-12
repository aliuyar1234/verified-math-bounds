module

public import Track175.GridSound
public import Track175.GridData
public import Track175.Dual

@[expose] public section

/-! Independent end-to-end check of the line tests at steps 1/8 and 1/4. -/
noncomputable section
namespace Track175
open Real

theorem line_majorant : Majorant 1000 lineWitness := by
  constructor
  · norm_num [lineWitness]
  intro t ht
  have he : t * lineWitness t = Grid.polynomial t := by
    unfold lineWitness Grid.polynomial
    rw [sinc_of_ne_zero ht.ne', sinc_of_ne_zero (show t / 8 ≠ 0 by positivity),
      sinc_of_ne_zero (show t / 4 ≠ 0 by positivity), sinc_of_ne_zero (show t / 2 ≠ 0 by positivity)]
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ ht
  rw [he]
  rcases le_or_gt t 3 with hl | hl
  · exact Grid.small ht.le hl
  rcases le_or_gt 48 t with hu | hu
  · exact Grid.large hu
  refine Grid.cover_correct Grid.grid_checked (by decide) ?_
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem line_density_bound : m₁ ≤ 4 / 25 :=
  dual_bound (by norm_num) le_rfl (by norm_num) line_majorant line_cost

theorem line_coloring_bound : 7 ≤ χₘ := by
  have h : (↑(6 : ℕ) : ℝ) * m₁ < 1 := by norm_num; linarith [line_density_bound]
  simpa using coloring_lower_bound h

end Track175
