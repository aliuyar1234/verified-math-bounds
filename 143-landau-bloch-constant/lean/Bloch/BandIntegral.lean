import Bloch.Hermite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Metric Polynomial MeasureTheory
open scoped Interval

namespace Bloch

theorem cubic_integral (a b c d : ℝ) :
    (∫ t in (0:ℝ)..1, (cubic a b c d).eval t) = (a+b+c+d)/4 := by
  let P : ℝ[X] := C a*X + C (3*(b-a)/2)*X^2 + C (a-2*b+c)*X^3 + C ((-a+3*b-3*c+d)/4)*X^4
  have eq (t : ℝ) : P.derivative.eval t = (cubic a b c d).eval t := by
    norm_num [P, cubic, derivative_X_pow]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (0:ℝ) 1) => (eq t) ▸ P.hasDerivAt t)
    ((cubic a b c d).continuous.intervalIntegrable ..)
  rw [H]
  simp [P]
  ring

/-- Integrated exponential tangent in the unit coordinate. Its only analytic
input is the pointwise lower envelope along the band. -/
theorem exponential_band {a b c d m : ℝ} (hm : 0 < m) {F : ℝ → ℝ}
    (hi : IntervalIntegrable (fun t => Real.exp (F t)) volume 0 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (cubic a b c d).eval t ≤ F t) :
    m * (1 - Real.log m + (a+b+c+d)/4) ≤ ∫ t in (0:ℝ)..1, Real.exp (F t) := by
  let H (t : ℝ) := (cubic a b c d).eval t
  have hH : Continuous H := (cubic a b c d).continuous
  have htan (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : m*(1-Real.log m + H t) ≤ Real.exp (F t) := by
    have hh := Real.add_one_le_exp (F t - Real.log m)
    rw [Real.exp_sub, Real.exp_log hm, le_div_iff₀ hm] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left (h t ht) hm.le]
  have hx := intervalIntegral.integral_mono_on zero_le_one
    (((continuous_const.add hH).const_mul m).intervalIntegrable ..) hi htan
  rw [intervalIntegral.integral_const_mul] at hx
  simp only [Pi.add_apply] at hx
  rw [intervalIntegral.integral_add intervalIntegrable_const (hH.intervalIntegrable ..),
    intervalIntegral.integral_const] at hx
  simpa only [H, sub_zero, one_smul, cubic_integral] using hx

end Bloch
