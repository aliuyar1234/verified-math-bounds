import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Real
open scoped ComplexConjugate

namespace Grothendieck

def planarSq (p : ℝ × ℝ) : ℝ := p.1^2+p.2^2

private theorem planar_integral {b : ℝ} (hb : 0 < b) :
    (∫ p : ℝ × ℝ, Real.exp (-b*planarSq p)) = π/b := by
  have he (p : ℝ × ℝ) : Real.exp (-b*planarSq p) =
      Real.exp (-b*p.1^2) * Real.exp (-b*p.2^2) := by
    rw [← Real.exp_add]
    congr 1
    unfold planarSq
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => Real.exp (-b*u^2)) (fun u : ℝ => Real.exp (-b*u^2)), integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]

private noncomputable def factor (w : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-w * ((planarSq p : ℝ) : ℂ))

private theorem factor_norm (w : ℂ) (p : ℝ × ℝ) :
    ‖factor w p‖ = Real.exp (-w.re * planarSq p) := by
  simp [factor, Complex.norm_exp, Complex.mul_re]

/-- Joint complex Gaussian density in the unitary sum/difference coordinates.
Each complex integration variable is represented by its two real coordinates. -/
noncomputable def diagonalDensity (x : ℂ) (p : (ℝ×ℝ) × (ℝ×ℝ)) : ℂ :=
  ((π : ℂ)^2 * (1-x^2))⁻¹ *
    (factor (1+x)⁻¹ p.1 * factor (1-x)⁻¹ p.2)

theorem diagonalDensity_exp (x : ℂ) (p : (ℝ×ℝ) × (ℝ×ℝ)) :
    diagonalDensity x p = ((π : ℂ)^2*(1-x^2))⁻¹ *
      Complex.exp (-((1+x)⁻¹)*(planarSq p.1 : ℂ) - (1-x)⁻¹*(planarSq p.2 : ℂ)) := by
  simp only [diagonalDensity, factor, sub_eq_add_neg, neg_mul, Complex.exp_add]

theorem integrable_planarPair {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun p : (ℝ×ℝ) × (ℝ×ℝ) => Real.exp (-δ*(planarSq p.1+planarSq p.2))) := by
  have hp : Integrable (fun p : ℝ × ℝ => Real.exp (-δ*planarSq p)) := by
    by_contra hn
    have := integral_undef hn
    rw [planar_integral hd] at this
    exact (ne_of_gt (div_pos Real.pi_pos hd)) this
  convert! hp.mul_prod hp using 2 with p
  rw [← Real.exp_add]
  congr 1
  ring

theorem diagonalDensity_mass (x : ℂ) (hx : |x.re| < 1) :
    (∫ p : (ℝ×ℝ) × (ℝ×ℝ), ‖diagonalDensity x p‖) = ‖1-x^2‖/(1-x.re^2) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hp : (1+x : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : (1-x : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hfac : 1-x^2 = (1+x)*(1-x) := by ring
  have h0 : 1-x^2 ≠ 0 := hfac ▸ mul_ne_zero hp hm
  let a := ((1+x)⁻¹).re
  let b := ((1-x)⁻¹).re
  have ha : a = (1+x.re)/Complex.normSq (1+x) := by simp [a, Complex.inv_re, div_eq_mul_inv]
  have hb : b = (1-x.re)/Complex.normSq (1-x) := by simp [b, Complex.inv_re, div_eq_mul_inv]
  have ha0 : 0 < a := ha ▸ div_pos (by linarith) (Complex.normSq_pos.mpr hp)
  have hb0 : 0 < b := hb ▸ div_pos (by linarith) (Complex.normSq_pos.mpr hm)
  have hden : 0 < 1-x.re^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+x.re by linarith)]
  have hid : a*b*‖1-x^2‖^2 = 1-x.re^2 := by
    rw [← Complex.normSq_eq_norm_sq, hfac, Complex.normSq_mul, ha, hb]
    field_simp [ne_of_gt (Complex.normSq_pos.mpr hp), ne_of_gt (Complex.normSq_pos.mpr hm)]
    ring
  simp only [diagonalDensity, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, factor_norm]
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul (fun u => Real.exp (-a*planarSq u)) (fun u => Real.exp (-b*planarSq u)), planar_integral ha0,
    planar_integral hb0]
  change ((π^2 * ‖1-x^2‖)⁻¹ * (π/a * (π/b))) = _
  field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr h0, ha0.ne', hb0.ne', hden.ne']
  nlinarith only [hid]

end Grothendieck
