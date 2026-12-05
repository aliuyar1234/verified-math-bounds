import DiffBases.LagMoment
import DiffBases.PeakInputs
import DiffBases.SpillGeometry

open Real Set MeasureTheory

namespace DiffBases

open Certificate

private theorem wL : trialFrequency*shortPeriod=2*π := by
  unfold shortPeriod; field_simp [trialFrequency_pos.ne']

private theorem posL : 0 < shortPeriod := div_pos (by positivity) trialFrequency_pos

private theorem cos_abs (x : ℝ) : cos (trialFrequency*|x|)=cos (trialFrequency*x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,cos_neg]

theorem short_folded_cos (z : ℝ) :
    cos (trialFrequency*‖(z:AddCircle shortPeriod)‖) = cos (trialFrequency*z) := by
  rw [AddCircle.norm_eq,cos_abs]
  let k := round (shortPeriod⁻¹*z)
  change cos (trialFrequency*(z-(k:ℝ)*shortPeriod))=_
  rw [show trialFrequency*(z-(k:ℝ)*shortPeriod)=trialFrequency*z-k*(2*π) by linear_combination -(k:ℝ)*wL,
    cos_sub_int_mul_two_pi]

theorem short_folded_cost {s z : ℝ} (hs : 0 ≤ s) (hz : s ≤ ‖(z:AddCircle shortPeriod)‖) :
    1-cos (trialFrequency*s) ≤ 1-cos (trialFrequency*z) := by
  have H := AddCircle.norm_le_half_period shortPeriod (x:=(z:AddCircle shortPeriod)) posL.ne'
  rw [abs_of_pos posL] at H
  have hπ : trialFrequency*‖(z:AddCircle shortPeriod)‖ ≤ π := by
    linarith [mul_le_mul_of_nonneg_left H trialFrequency_pos.le,wL]
  rw [← short_folded_cos z]
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg trialFrequency_pos.le hs) hπ
    (mul_le_mul_of_nonneg_left hz trialFrequency_pos.le)) _

theorem doubled_folded_cost {s z : ℝ} (hs : 0 ≤ s) (hd : |z| ≤ 1001/1000)
    (hz : s ≤ ‖(z:AddCircle (2*shortPeriod))‖)
    (hside : |z| ≤ shortPeriod/2 ∨ s ≤ shortPeriod-1001/1000) :
    1-cos (trialFrequency*s) ≤ 1-cos (trialFrequency*z) := by
  have H : s ≤ |z| := hz.trans QuotientAddGroup.norm_mk_le_norm
  rw [← cos_abs z]
  by_cases h : |z| ≤ shortPeriod/2
  · have hπ : trialFrequency*|z| ≤ π := by linarith [mul_le_mul_of_nonneg_left h trialFrequency_pos.le,wL]
    exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg trialFrequency_pos.le hs) hπ
      (mul_le_mul_of_nonneg_left H trialFrequency_pos.le)) _
  · have hs' := hside.resolve_left h
    have hg : s ≤ shortPeriod-|z| := by linarith
    have hπ : trialFrequency*(shortPeriod-|z|) ≤ π := by
      have hh : shortPeriod-|z| ≤ shortPeriod/2 := by linarith [not_le.mp h]
      linarith [mul_le_mul_of_nonneg_left hh trialFrequency_pos.le,wL]
    have ha := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg trialFrequency_pos.le hs) hπ (mul_le_mul_of_nonneg_left hg trialFrequency_pos.le)
    rw [mul_sub,wL,cos_two_pi_sub] at ha
    exact sub_le_sub_left ha _

/-- A translated window centered beyond l can only see residual lags
at folded distance at least l minus the window radius. -/
theorem remote_window_charge {L η l c z K : ℝ} (he : 0 < η) (hK : 0 ≤ K)
    (hfar : l ≤ ‖(c:AddCircle L)‖)
    (hcost : l-η ≤ ‖(z:AddCircle L)‖ → K ≤ 1-cos (trialFrequency*z)) :
    K*circleWindow L η (c:AddCircle L) z ≤ 1-cos (trialFrequency*z) := by
  by_cases h : η ≤ ‖(c:AddCircle L)-(z:AddCircle L)‖
  · rw [circleWindow_off he h,mul_zero]
    exact sub_nonneg.mpr (cos_le_one _)
  · have hz : l-η ≤ ‖(z:AddCircle L)‖ := by linarith [norm_sub_norm_le (c:AddCircle L) (z:AddCircle L),not_le.mp h]
    have hW : circleWindow L η (c:AddCircle L) z ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW hK : K*circleWindow L η (c:AddCircle L) z ≤ K).trans (hcost hz)

end DiffBases
