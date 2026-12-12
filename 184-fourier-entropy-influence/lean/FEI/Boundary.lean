module

public import FEI.Curvature

/-! Scalar estimates for the entropy loss of a moving bit in (F3).
The first term of the odd logarithm series gives a common lower bound
for the pair entropy. The boundary estimate then reduces to a square. -/
@[expose] public section
noncomputable section
namespace FEI
open Real

theorem log_diff_lower {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    2 * (x-y)/(x+y) ≤ log x - log y := by
  have hx := hy.trans_le h
  have hp : 0 < x+y := by positivity
  let z := (x-y)/(x+y)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) hp.le
  have hu : z < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (1+z)/(1-z) = x/y := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    unfold z
    field_simp
    ring
  have ht := sum_range_le_log_div hz hu 1
  rw [he,log_div hx.ne' hy.ne'] at ht
  norm_num [Finset.sum_range_succ] at ht
  rw [mul_div_assoc]
  linarith only [ht]

private theorem pair_lower {z : ℝ} (hz : 0 ≤ z) :
    log (1+z) + 2*z/(1+2*z) ≤ (1+z)*log (1+z) - z*log z := by
  rcases hz.eq_or_lt with h|h
  · simp [← h]
  have hl := log_diff_lower h (show z ≤ 1+z by linarith)
  rw [show 1+z-z = 1 by ring, show 1+z+z = 1+2*z by ring] at hl
  have he := mul_le_mul_of_nonneg_left hl hz
  rw [← mul_div_assoc,mul_one,mul_comm z 2] at he
  linarith only [he]

theorem boundary_log_all {u b : ℝ} (hp : 0 < u+b) :
    3 + 2 * log (u+b) ≤ ((1+u^2)*log (1+u^2) - u^2*log (u^2)) + (2+2*b^2) := by
  have hl := log_le_sub_one_of_pos (show 0 < (u+b)^2/(1+u^2) by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at hl
  push_cast at hl
  have he : (u+b)^2/(1+u^2) ≤ 2*u^2/(1+2*u^2) + 2*b^2 := by
    field_simp
    linarith only [sq_nonneg ((1+2*u^2)*b-u)]
  linarith only [hl,he,pair_lower (sq_nonneg u)]

theorem boundary_log {u b : ℝ} (_hu : 0 ≤ u) (_hb : 0 ≤ b) (_hb' : b ≤ 1/3) (hp : 0 < u+b) :
    3 + 2 * log (u+b) ≤ ((1+u^2)*log (1+u^2) - u^2*log (u^2)) + (2+2*b^2) :=
  boundary_log_all hp

theorem interior_log {u : ℝ} :
    3 + log (u^2+1/6) ≤ ((1+u^2)*log (1+u^2) - u^2*log (u^2)) + 2 := by
  have hl := log_diff_lower (show 0 < u^2+1/6 by positivity) (show u^2+1/6 ≤ 1+u^2 by linarith)
  have he : 1 ≤ 2 * (1+u^2-(u^2+1/6))/(1+u^2+(u^2+1/6)) + 2*u^2/(1+2*u^2) := by
    field_simp
    linarith only [sq_nonneg u]
  linarith only [hl,he,pair_lower (sq_nonneg u)]

end FEI
