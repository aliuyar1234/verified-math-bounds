import Grothendieck.Gaussian
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace Grothendieck

private abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)

private noncomputable def projection {d k : ℕ} (u : Fin k → E d) (g : E d) : E k :=
  WithLp.toLp 2 (fun i => inner ℂ g (u i))

private theorem real_part_inner {d : ℕ} (x y : E d) : inner ℝ x y = (inner ℂ x y).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem projection_dual {d k : ℕ} (u : Fin k → E d) (g : E d) (t : E k) :
    inner ℝ (projection u g) t = inner ℝ g (∑ i, conj (t i) • u i) := by
  rw [real_part_inner, real_part_inner, inner_sum]
  change (∑ i, t i * star (inner ℂ g (u i))).re = _
  simp only [Complex.re_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  change (t i * conj (inner ℂ g (u i))).re = (conj (t i) * inner ℂ g (u i)).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Characteristic function of all simultaneous projections of a single Gaussian draw. -/
theorem gaussianProjection_charFun {d k : ℕ} (u : Fin k → E d) (t : E k) :
    charFun ((properGaussian d).map (fun g => WithLp.toLp 2 (fun i => inner ℂ g (u i)))) t =
      Complex.exp (-((‖∑ i, conj (t i) • u i‖ : ℝ) : ℂ)^2/4) := by
  change charFun ((halfGaussian (E d)).map (projection u)) t = _
  rw [← halfGaussian_charFun, charFun_apply, integral_map, charFun_apply]
  · simp only [projection_dual]
  · unfold projection
    fun_prop
  · fun_prop

/-- The Gram matrix determines the complete joint law of the projections. -/
theorem gaussianProjection_eq_of_gram {d e k : ℕ} (u : Fin k → E d) (v : Fin k → E e)
    (huv : ∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j)) :
    (properGaussian d).map (fun g => WithLp.toLp 2 (fun i => inner ℂ g (u i))) =
      (properGaussian e).map (fun g => WithLp.toLp 2 (fun i => inner ℂ g (v i))) := by
  apply Measure.ext_of_charFun
  funext t
  rw [gaussianProjection_charFun, gaussianProjection_charFun]
  have hnorm (a : Fin k → ℂ) : ‖∑ i, a i • u i‖ = ‖∑ i, a i • v i‖ := by
    have hh : inner ℂ (∑ i, a i • u i) (∑ i, a i • u i) =
        inner ℂ (∑ i, a i • v i) (∑ i, a i • v i) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, huv]
    have hsq : ‖∑ i, a i • u i‖^2 = ‖∑ i, a i • v i‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hh]
    nlinarith [norm_nonneg (∑ i, a i • u i), norm_nonneg (∑ i, a i • v i)]
  rw [hnorm]

end Grothendieck
