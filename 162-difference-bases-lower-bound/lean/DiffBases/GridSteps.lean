import DiffBases.KernelGrid
import DiffBases.KernelInterpolation

namespace DiffBases.KernelGrid

open Real

private def rem20 (t : ℚ) : ℚ := |t|^21 / (21:ℕ).factorial

/-- Rational tests for the two components of a microscopic rotation. The
half-angle identity lets the same sine Taylor bound check the cosine. -/
def stepCheck (q : ℤ) (w : Pair) (t : ℚ) : Bool :=
  let s := Trig.sineTaylor 20 t
  let h := Trig.sineTaylor 20 (t/2)
  let e := rem20 (t/2)
  decide (|(w.y:ℚ)/q-s| + rem20 t ≤ 2/(q:ℚ)) &&
  decide (|(w.x:ℚ)/q-(1-2*h^2)| + 2*e*(2+e) ≤ 2/(q:ℚ))

theorem stepCheck_sound (q : ℤ) (w : Pair) (t : ℚ) (ok : stepCheck q w t = true) :
    ‖point q w-phase t‖ ≤ 4/(q:ℝ) := by
  simp only [stepCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  let s := Trig.sineTaylor 20 t
  let h := Trig.sineTaylor 20 (t/2)
  let e := rem20 (t/2)
  have he : |sin ((t:ℝ)/2)-(h:ℝ)| ≤ (e:ℝ) := by
    simpa [h,e,rem20] using Trig.sineTaylor_error 20 (t/2)
  have hsum : |sin ((t:ℝ)/2)+(h:ℝ)| ≤ 2+(e:ℝ) := by
    have H := abs_add_le (sin ((t:ℝ)/2)) (h:ℝ)
    have hh := abs_add_le ((h:ℝ)-sin ((t:ℝ)/2)) (sin ((t:ℝ)/2))
    rw [sub_add_cancel,abs_sub_comm] at hh
    linarith [abs_sin_le_one ((t:ℝ)/2)]
  have hsquare : |sin ((t:ℝ)/2)^2-(h:ℝ)^2| ≤ (e:ℝ)*(2+(e:ℝ)) := by
    rw [sq_sub_sq,abs_mul]
    rw [mul_comm |sin ((t:ℝ)/2)+(h:ℝ)|]
    exact mul_le_mul he hsum (abs_nonneg _) ((abs_nonneg _).trans he)
  have half : cos (t:ℝ) = 1-2*sin ((t:ℝ)/2)^2 := by
    conv_lhs => rw [show (t:ℝ)=2*((t:ℝ)/2) by ring,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq ((t:ℝ)/2)]
  have hsc : |(w.y:ℝ)/q-(s:ℝ)|+(rem20 t:ℝ) ≤ 2/(q:ℝ) := by exact_mod_cast ok.1
  have hcc : |(w.x:ℝ)/q-(1-2*(h:ℝ)^2)|+2*(e:ℝ)*(2+e) ≤ 2/(q:ℝ) := by exact_mod_cast ok.2
  have hh : |(1-2*(h:ℝ)^2)-cos (t:ℝ)| ≤ 2*(e:ℝ)*(2+e) := by
    rw [half,show 1-2*(h:ℝ)^2-(1-2*sin ((t:ℝ)/2)^2) = 2*(sin ((t:ℝ)/2)^2-(h:ℝ)^2) by ring,abs_mul]
    norm_num
    linarith
  have hc := (abs_sub_le (w.x/(q:ℝ)) (1-2*(h:ℝ)^2) (cos (t:ℝ))).trans ((add_le_add le_rfl hh).trans hcc)
  have hsin : |(s:ℝ)-sin t| ≤ (rem20 t:ℝ) := by
    rw [abs_sub_comm]
    simpa [s,rem20] using Trig.sineTaylor_error 20 t
  have hy := (abs_sub_le (w.y/(q:ℝ)) (s:ℝ) (sin t)).trans ((add_le_add le_rfl hsin).trans hsc)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point,phase,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact (add_le_add hc hy).trans_eq (by ring)

end DiffBases.KernelGrid
