import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith

open Complex Set Metric MeasureTheory
open scoped Interval

namespace Bloch

/-- Uniform radial bound for f(z)/z used before the iterated Schwarz steps.
The logarithmic constant equals artanh(s)/s. -/
theorem source_growth {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv f z‖ ≤ 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : ‖z‖ ≤ s) :
    ‖f z - f 0‖ ≤ ‖z‖ * (Real.log (1+s) - Real.log (1-s))/(2*s) := by
  let F (t : ℝ) := f ((t : ℂ)*z)
  let A (t : ℝ) := (Real.log (1+s*t) - Real.log (1-s*t))/(2*s)
  let B (t : ℝ) := 1/(1-(s*t)^2)
  have st (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ s*t ∧ s*t < 1 :=
    ⟨mul_nonneg hs.le ht.1, (mul_le_of_le_one_right hs.le ht.2).trans_lt hs1⟩
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1-(s*t)^2 := by
    obtain ⟨h0,h1⟩ := st t ht
    nlinarith
  have fd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (deriv f ((t : ℂ)*z) * z) t := by
    have mem : (t : ℂ)*z ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hz.trans_lt hs1)
    have dc := (hd.differentiableAt (isOpen_ball.mem_nhds mem)).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const z)
    simpa [F, Function.comp_def] using! dc.comp_ofReal
  have bcont : ContinuousOn B (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) (fun t ht => (hh t ht).ne')
  have ad (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt A (B t) t := by
    obtain ⟨st0,st1⟩ := st t ht
    have hd₁ := (((hasDerivAt_id t).const_mul s).const_add 1).log
      (show 1+s*t ≠ 0 by linarith)
    have hd₂ := (((hasDerivAt_id t).const_mul s).const_sub 1).log
      (show 1-s*t ≠ 0 by linarith)
    convert! (hd₁.sub hd₂).div_const (2*s) using 1
    change 1/(1-(s*t)^2) = (s*1/(1+s*t) - -(s*1)/(1-s*t))/(2*s)
    rw [show 1-(s*t)^2 = (1+s*t)*(1-s*t) by ring]
    field_simp [hs.ne', show 1+s*t ≠ 0 by linarith, show 1-s*t ≠ 0 by linarith]
    ring
  have ib := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ad t (by rwa [uIcc_of_le zero_le_one] at ht)) (bcont.intervalIntegrable ..)
  have bd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ‖deriv F t‖ ≤ ‖z‖*B t := by
    have hc := mem_Icc_of_Ioo ht
    have hz' : ‖(t : ℂ)*z‖ ≤ s*t := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht.1, mul_comm t]
      exact mul_le_mul_of_nonneg_right hz ht.1.le
    have hzD := mem_ball_zero_iff.mpr (hz'.trans_lt (st t hc).2)
    have up := hb ((t : ℂ)*z) hzD
    rw [(fd t hc).deriv, norm_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    apply (le_div_iff₀ (hh t hc)).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) 1)
      (norm_nonneg (deriv f ((t : ℂ)*z)))).trans (by simpa only [mul_comm] using up)
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (fun t ht => (fd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (fd t (mem_Icc_of_Ioo ht)).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall bd) ((bcont.const_mul ‖z‖).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul, ib] at h
  simpa [F, A, mul_div_assoc] using h

end Bloch
