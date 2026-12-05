import DiffBases.ContinuousFourier
import DiffBases.SpectralPruning
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace DiffBases

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def densityLaw (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem density_probability {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) : IsProbabilityMeasure (densityLaw f) := by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hnn),hi]
  norm_num

/-- Pair integration against a density recovers its autocorrelation for every
bounded measurable test of the lag. -/
theorem density_difference_law {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ t, ‖g t‖ ≤ K) :
    (∫ p : ℝ × ℝ, g (p.2-p.1) ∂(densityLaw f).prod (densityLaw f)) =
      ∫ t, g t * correlation f t := by
  let P (p : ℝ × ℝ) := g (p.2-p.1) * (f p.1*f p.2)
  have hP : Integrable P (volume.prod volume) := (hf.mul_prod hf).bdd_mul
    ((hg.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ hK _)
  let S := MeasurableEquiv.shearAddRight ℝ
  have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) := measurePreserving_prod_add _ _
  have hs := hS.integrable_comp_of_integrable hP
  calc
    _ = ∫ p, P p ∂volume.prod volume := by
      unfold densityLaw
      rw [prod_withDensity hm.ennreal_ofReal hm.ennreal_ofReal,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by filter_upwards with p; finiteness)]
      apply integral_congr_ae
      filter_upwards with p
      simp only [P, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn _),smul_eq_mul]
      ring
    _ = ∫ p, (P ∘ S) p ∂volume.prod volume := (hS.integral_comp' P).symm
    _ = _ := by
      rw [integral_prod_symm _ hs]
      change (∫ t, ∫ x, g (x+t-x)*(f x*f (x+t))) = _
      simp only [add_sub_cancel_left,integral_const_mul,correlation]

theorem density_short_cost_lower {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) {m ω : ℝ} (hω : 0 < ω)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ correlation f t) :
    2*m*(1-sin ω/ω) ≤ ∫ p, shortCost ω p ∂(densityLaw f).prod (densityLaw f) := by
  let J := Icc (-1 : ℝ) 1
  let g (t : ℝ) := J.indicator (fun t ↦ 1-cos (ω*t)) t
  have hg : Measurable g := (by fun_prop : Measurable (fun t : ℝ ↦ 1-cos (ω*t))).indicator measurableSet_Icc
  have hK (t : ℝ) : ‖g t‖ ≤ 2 := by
    by_cases h : t ∈ J
    · simp [g,h,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
      linarith [neg_one_le_cos (ω*t)]
    · simp [g,h]
  have e (p : ℝ × ℝ) : shortCost ω p = g (p.2-p.1) := by
    have hc : cos (ω*(p.1-p.2)) = cos (ω*(p.2-p.1)) := by
      rw [show ω*(p.1-p.2) = -(ω*(p.2-p.1)) by ring,cos_neg]
    by_cases he : p.2-p.1 ∈ J
    · have h : |p.1-p.2| ≤ 1 := (abs_sub_comm p.2 p.1) ▸ abs_le.mpr he
      simp [shortCost,g,he,h,hc]
    · have h : ¬|p.1-p.2| ≤ 1 := by rw [abs_sub_comm,abs_le]; exact he
      simp [shortCost,g,he,h]
  simp_rw [e]
  rw [density_difference_law hm hf hnn hg hK]
  have ei (t : ℝ) : g t*correlation f t = J.indicator (fun t ↦ (1-cos (ω*t))*correlation f t) t := by
    by_cases hh : t ∈ J <;> simp [g,hh]
  simp_rw [ei]
  rw [integral_indicator measurableSet_Icc]
  have ht : Continuous (fun t : ℝ ↦ m*(1-cos (ω*t))) := by fun_prop
  have hprod : Integrable (fun t ↦ (1-cos (ω*t))*correlation f t) :=
    (correlation_mass hf).1.bdd_mul (by fun_prop)
      (Filter.Eventually.of_forall fun t ↦ show ‖1-cos (ω*t)‖ ≤ 2 from
        abs_le.mpr ⟨by linarith [cos_le_one (ω*t)],by linarith [neg_one_le_cos (ω*t)]⟩)
  calc 2*m*(1-sin ω/ω) = ∫ t in J, m*(1-cos (ω*t)) := by
         rw [integral_const_mul,show (∫ t in J, 1-cos (ω*t)) = _ from interval_test_integral hω]; ring
       _ ≤ _ := by
         apply integral_mono_ae ht.integrableOn_Icc hprod.integrableOn
         filter_upwards [hfloor] with t hh
         rw [mul_comm m]
         exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (cos_le_one _))

theorem spectral_test_of_density_floor {J : Type*} [Fintype J] {f : ℝ → ℝ}
    (hm : Measurable f) (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    {m : ℝ} (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ correlation f t)
    {φ : ℝ → ℝ} (hφ : Integrable φ (densityLaw f)) (k : ℝ) (ω q u : J → ℝ)
    (hω : ∀ j, 0 < ω j) (hq : ∀ j, 0 ≤ q j) (hu : ∀ j, 0 < u j)
    (hcap : ∀ j, 1-u j^2 ≤ 2*m*(1-sin (ω j)/ω j))
    (hclique : ∀ n : ℕ, ∀ (x w : Fin n → ℝ), CliqueLaw x w →
      (∑ i, φ (x i)*w i) ≤ k + ∑ j, q j*sqrt (1-
        ∑ p : Fin n × Fin n, shortCost (ω j) (x p.1,x p.2)*(w p.1*w p.2))) :
    (∫ x, φ x ∂densityLaw f) ≤ k + ∑ j, q j*u j := by
  let : IsProbabilityMeasure (densityLaw f) := density_probability hf hnn hi
  exact line_pruned_spectral_estimate _ hφ k ω q u hq hu
    (fun j ↦ (hcap j).trans (density_short_cost_lower hm hf hnn (hω j) hfloor)) hclique

end DiffBases
