import Dobrowolski.PrimeBounds

namespace Dobrowolski

open Real

/-- Beyond this cutoff the elementary modulus-30 estimates give both
Chebyshev constants directly. -/
theorem theta_bounds_large {x : ℝ} (hx : 1048576 ≤ x) :
    (918:ℝ)/1000*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1109:ℝ)/1000*x := by
  have hx0 : 0 < x := by linarith
  let t := x^(1/4:ℝ)
  have ht0 : 0 < t := rpow_pos_of_pos hx0 _
  have ht4 : t^4 = x := by
    change (x^(1/4:ℝ))^4 = x
    rw [← rpow_natCast, ← rpow_mul hx0.le]
    norm_num
  have ht : 32 ≤ t := by
    by_contra! h
    have := pow_lt_pow_left₀ h ht0.le (by decide : (4:ℕ) ≠ 0)
    linarith only [this,ht4,hx]
  have hlog32 : log 32 ≤ 4 := by
    rw [show (32:ℝ) = 2^5 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  have hex : exp 1 ≤ (32:ℝ) := by linarith [exp_one_lt_three]
  have htlog := log_div_self_antitoneOn hex (hex.trans ht) ht
  change log t/t ≤ log 32/32 at htlog
  have hlog : log x ≤ t/2 := by
    rw [← ht4, log_pow]
    have := (div_le_div_iff₀ ht0 (by norm_num : (0:ℝ)<32)).mp htlog
    norm_num only [Nat.cast_ofNat]
    nlinarith only [this,mul_nonneg ht0.le (sub_nonneg.mpr hlog32)]
  have hsquare : x^(1/2:ℝ) = t^2 := by
    dsimp [t]
    rw [← rpow_natCast, ← rpow_mul hx0.le]
    norm_num
  have hsix : 2 ≤ x^(1/6:ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
    norm_num
    linarith
  have hthree : x^(1/3:ℝ) ≤ t^2/2 := by
    have h := mul_le_mul_of_nonneg_left hsix (rpow_nonneg hx0.le (1/3:ℝ))
    rw [← rpow_add hx0, show (1/3:ℝ)+1/6 = 1/2 by norm_num, hsquare] at h
    linarith
  have hscale : 1024*t^2 ≤ x := by
    have ht2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) ht 2
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2),ht4]
  have hsmall : 5*(1+log x) ≤ (85:ℝ)/1024*t^2 := by
    nlinarith only [hlog, ht, mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have hpp := psi_sub_theta_quarter (x := x) (by linarith)
  change _ ≤ log 4*(x^(1/2:ℝ)+x^(1/3:ℝ)) + 2*log x*t at hpp
  rw [hsquare] at hpp
  have hfour : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hfour' : log 4 ≤ (1387:ℝ)/1000 := by rw [log_four_eq]; linarith [log_two_lt_d9]
  have hpowers : Chebyshev.psi x - Chebyshev.theta x ≤ 3081/1000*t^2 := by
    have hc := mul_le_mul_of_nonneg_left hthree hfour
    have hs := mul_le_mul_of_nonneg_right hfour' (sq_nonneg t)
    nlinarith only [hpp,hc,hs,mul_nonneg ht0.le (sub_nonneg.mpr hlog)]
  have hψ := (chebyshevPsi_mod30 (x := x) (by linarith)).1
  obtain ⟨hl,hu⟩ := chebyshevSlope_bounds
  constructor
  · have h := mul_le_mul_of_nonneg_right hl.le hx0.le
    linarith only [hψ,h,hsmall,hpowers,hscale,hx0.le]
  · have h := (Chebyshev.theta_le_psi x).trans (chebyshevPsi_upper (by linarith : 1 ≤ x))
    have ht2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) ht 2
    have hs := pow_le_pow_left₀ (show 0 ≤ 1+log x by linarith [log_nonneg (by linarith : 1 ≤ x)])
      (by linarith : 1+log x ≤ (17:ℝ)/32*t) 2
    have hmain := mul_le_mul_of_nonneg_right hu.le hx0.le
    nlinarith only [h,hmain,hs,hscale,ht2]

end Dobrowolski
