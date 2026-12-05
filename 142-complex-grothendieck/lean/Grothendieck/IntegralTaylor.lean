import Grothendieck.OddTaylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Metric Complex
open scoped Real

namespace Grothendieck

private theorem taylor_circle {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    taylorCoefficient f n = (2 * π * I)⁻¹ *
      (∮ z in C(0,r), (1/z^(n+1)) * f z) := by
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [sub_zero, smul_eq_mul] at hh
  rw [hh]
  unfold taylorCoefficient
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]

/-- A common integrable bound on one circle permits coefficient extraction before
integration. The integrand can have discontinuities in the integration variable. -/
theorem taylorCoefficient_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (F : ℂ → Ω → ℂ) (hm : Measurable (Function.uncurry F))
    {r : ℝ} (hr : 0 < r) (hn : ∀ p, DifferentiableOn ℂ (fun z => F z p) (closedBall 0 r))
    (hf : DifferentiableOn ℂ (fun z => ∫ p, F z p ∂μ) (closedBall 0 r))
    (B : Ω → ℝ) (hi : Integrable B μ) (hb : ∀ z ∈ sphere (0 : ℂ) r, ∀ p, ‖F z p‖ ≤ B p)
    (n : ℕ) : taylorCoefficient (fun z => ∫ p, F z p ∂μ) n =
      ∫ p, taylorCoefficient (fun z => F z p) n ∂μ := by
  let c (t : ℝ) := circleMap 0 r t
  let w (t : ℝ) := (c t * I) * (1/(c t)^(n+1))
  have hw (t) : ‖w t‖ = r * (1/r^(n+1)) := by
    simp [w,c,norm_pow,norm_circleMap_zero,abs_of_pos hr]
  let ν := volume.restrict (Set.uIoc (0 : ℝ) (2*π))
  have : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hint : Integrable (fun q : ℝ × Ω => w q.1 * F (c q.1) q.2) (ν.prod μ) := by
    apply ((integrable_const (μ := ν) (r*(1/r^(n+1)))).mul_prod hi).mono'
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · dsimp [w,c]; fun_prop
      · exact hm.comp ((by dsimp [c]; fun_prop : Measurable (fun q : ℝ × Ω => c q.1)).prodMk measurable_snd)
    · apply ae_of_all
      intro q
      rw [norm_mul,hw]
      exact mul_le_mul_of_nonneg_left (hb _ (circleMap_mem_sphere _ hr.le _) _) (by positivity)
  have he : (∮ z in C(0,r), (1/z^(n+1))*(∫ p, F z p ∂μ)) =
      ∫ p, (∮ z in C(0,r), (1/z^(n+1))*F z p) ∂μ := by
    simp only [circleIntegral,deriv_circleMap,smul_eq_mul,← mul_assoc]
    change (∫ t in (0:ℝ)..(2*π), w t * ∫ p, F (c t) p ∂μ) =
      ∫ p, (∫ t in (0:ℝ)..(2*π), w t * F (c t) p) ∂μ
    simp_rw [← integral_const_mul]
    exact intervalIntegral_integral_swap hint
  rw [taylor_circle hr hf, he, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => (taylor_circle hr (hn p) n).symm)

end Grothendieck
