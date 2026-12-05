import Dobrowolski.PrimeCountingBase

namespace Dobrowolski.PrimeCounting

open Set Real Chebyshev MeasureTheory

private theorem log_large {x : ℝ} (hx : 100000 ≤ x) : 10 ≤ log x := by
  have hh : log 100000 = 5*log 10 := by
    rw [show (100000:ℝ)=10^5 by norm_num,log_pow]; norm_num
  linarith [log_le_log (by norm_num : (0:ℝ) < 100000) hx,log_ten_eq,log_two_gt_d9,log_five_gt_d9]

/-- Integrating the Chebyshev estimates gives the prime-counting barriers
at all real arguments at least one hundred thousand. -/
theorem primeCounting_bounds {x : ℝ} (hx : 100000 ≤ x) :
    (918:ℝ)/1000*x*(1+1/log x)/log x ≤ Nat.primeCounting ⌊x⌋₊ ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1247:ℝ)/1000*x/log x := by
  let φ (y : ℝ) := theta y/(y*log y^2)
  let g (y : ℝ) := (918:ℝ)/1000*y/log y^2
  let h (y : ℝ) := (138:ℝ)/1000*y/log y
  let g' (y : ℝ) := (918:ℝ)/1000*(1-2/log y)/log y^2
  let h' (y : ℝ) := (138:ℝ)/1000*(log y-1)/log y^2
  have dg {y : ℝ} (hy : 100000 ≤ y) : HasDerivAt g (g' y) y := by
    have hy' : y ≠ 0 := by linarith
    have hl : log y ≠ 0 := by linarith [log_large hy]
    convert! (((hasDerivAt_id y).const_mul ((918:ℝ)/1000)).div
      ((hasDerivAt_log hy').pow 2) (pow_ne_zero _ hl)) using 1
    dsimp [g']; field_simp
  have dh {y : ℝ} (hy : 100000 ≤ y) : HasDerivAt h (h' y) y := by
    have hy' : y ≠ 0 := by linarith
    have hl : log y ≠ 0 := by linarith [log_large hy]
    convert! (((hasDerivAt_id y).const_mul ((138:ℝ)/1000)).div (hasDerivAt_log hy') hl) using 1
    dsimp [h']; field_simp
  have hi : IntegrableOn φ (Icc 100000 x) volume :=
    (integrableOn_theta_div_id_mul_log_sq x).mono_set (Icc_subset_Icc_left (by norm_num))
  have hl := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g) (g' := g') hx
    (fun y hy => (dg hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (dg hy.1.le).hasDerivWithinAt) hi (fun y hy => by
      have hy' : 0 < y := by linarith [hy.1]
      have hly : 0 < log y := by linarith [log_large hy.1.le]
      have ht := (elementary_theta hy.1.le).1
      dsimp [g',φ]
      rw [div_le_div_iff₀ (sq_pos_of_pos hly) (mul_pos hy' (sq_pos_of_pos hly))]
      have hcut : (918:ℝ)/1000*(1-2/log y) ≤ 918/1000 := by
        have := div_pos (by norm_num : (0:ℝ) < 2) hly
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcut hy'.le |>.trans ht) (sq_nonneg (log y))])
  have hu := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := h) (g' := h') hx
    (fun y hy => (dh hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (dh hy.1.le).hasDerivWithinAt) hi (fun y hy => by
      have hy' : 0 < y := by linarith [hy.1]
      have hly : 0 < log y := by linarith [log_large hy.1.le]
      have ht := (elementary_theta hy.1.le).2
      dsimp [h',φ]
      rw [div_le_div_iff₀ (mul_pos hy' (sq_pos_of_pos hly)) (sq_pos_of_pos hly)]
      have hcut : (1109:ℝ)/1000 ≤ 138/1000*(log y-1) := by linarith [log_large hy.1.le]
      nlinarith only [mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hcut hy'.le)) (sq_nonneg (log y))])
  have hpi := primeCounting_eq_theta_div_log_add_integral (x := x) (by linarith)
  have ih₀ : IntervalIntegrable φ volume 2 100000 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (2:ℝ) ≤ 100000)).mpr
      (integrableOn_theta_div_id_mul_log_sq _)
  have ih₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hi
  change _ = _ + ∫ y in 2..x, φ y at hpi
  rw [← intervalIntegral.integral_add_adjacent_intervals ih₀ ih₁] at hpi
  have h₀ : g 100000 ≤ ∫ y in (2:ℝ)..100000, φ y := integral_base.1
  have h₁ : (∫ y in (2:ℝ)..100000, φ y) ≤ h 100000 := integral_base.2
  have hl' : g x ≤ _ := le_trans (le_of_eq (sub_add_cancel (g x) (g 100000)).symm) (add_le_add hl h₀)
  have hu' := add_le_add hu h₁
  rw [sub_add_cancel] at hu'
  have hlx : 0 < log x := by linarith [log_large hx]
  have hth := elementary_theta hx
  constructor
  · have hh := add_le_add (div_le_div_of_nonneg_right hth.1 hlx.le) hl'
    have he : (918:ℝ)/1000*x*(1+1/log x)/log x = 918/1000*x/log x + g x := by
      dsimp [g]; field_simp
    rw [he,hpi]
    linarith
  · have hh := add_le_add (div_le_div_of_nonneg_right hth.2 hlx.le) hu'
    have he : (1247:ℝ)/1000*x/log x = 1109/1000*x/log x + h x := by dsimp [h]; ring
    rw [he,hpi]
    linarith

end Dobrowolski.PrimeCounting
