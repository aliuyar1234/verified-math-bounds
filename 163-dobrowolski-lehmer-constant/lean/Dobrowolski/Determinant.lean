import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dobrowolski

open Polynomial Real

/-- Coefficientwise congruence yields one power of the modulus per root
in a resultant of two polynomials of the same degree. -/
theorem pow_dvd_resultant_of_coeff_congruence {R : Type*} [CommRing R]
    (p q : Polynomial R) (c : R) (hd : q.natDegree = p.natDegree)
    (hc : ∀ i, c ∣ q.coeff i - p.coeff i) :
    c ^ p.natDegree ∣ p.resultant q := by
  obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff c (q-p)).2 (by simpa using hc)
  let d := p.natDegree
  change c ^ d ∣ p.resultant q d q.natDegree
  rw [hd]
  have hq : q = C c * r + p * 1 := by rw [← hr]; ring
  rw [hq, resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl, resultant_C_mul_right]
  exact dvd_mul_right _ _

/-- Minimum of the entropy term arising from the proportion of off-circle roots. -/
theorem entropy_tangent {x a : ℝ} (t : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    -a * exp (t-1) ≤ x * log (x / a) - t * x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp [mul_nonneg ha.le (exp_pos (t-1)).le]
  have hz := log_le_sub_one_of_pos (div_pos (mul_pos ha (exp_pos (t-1))) hx)
  rw [log_div (mul_pos ha (exp_pos (t-1))).ne' hx.ne',
    log_mul ha.ne' (exp_pos _).ne', log_exp] at hz
  have hs : t + log a - log x ≤ a * exp (t-1) / x := by linarith
  have := (le_div_iff₀ hx).mp hs
  rw [log_div hx.ne' ha.ne']
  linarith only [show (t + log a - log x) * x ≤ a * exp (t - 1) from this]

/-- Eliminate the unknown off-circle fraction from R2's combined determinant
and discriminant estimate. N denotes the numerator in its equation (1);
D is the ordinary radial coefficient. -/
theorem eliminate_off_circle_fraction {N D L S r C h Q f : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hS : 0 < S) (hr : 0 < r) (hC : 0 < C) (hf : 0 ≤ f)
    (hdet : N + r^2 * f * log (f*C/(4*L*S)) - h*Q*f ≤ D * L) :
    N / (D + 4*S*r^2/C * exp (h*Q/r^2-1)) ≤ L := by
  have he := entropy_tangent (h*Q/r^2) hf (div_pos (show 0 < 4*L*S by positivity) hC)
  rw [show f / (4*L*S/C) = f*C/(4*L*S) by field_simp] at he
  have hmul := mul_le_mul_of_nonneg_left he (sq_nonneg r)
  have heq : r^2 * (f * log (f*C/(4*L*S)) - h*Q/r^2*f) =
      r^2 * f * log (f*C/(4*L*S)) - h*Q*f := by field_simp
  rw [heq] at hmul
  apply (div_le_iff₀ (show 0 < D + 4*S*r^2/C*exp (h*Q/r^2-1) by positivity)).2
  calc N ≤ D * L - (r^2 * f * log (f*C/(4*L*S)) - h*Q*f) := by linarith only [hdet]
    _ ≤ D * L - r^2 * (-(4*L*S/C) * exp (h*Q/r^2-1)) := sub_le_sub_left hmul _
    _ = _ := by ring

end Dobrowolski
