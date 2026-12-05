import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

open MeasureTheory Real Set
open scoped ENNReal

namespace DiffBases

private theorem weighted_pair_integral (f : ℝ → ℝ) (hf : Integrable f) (θ : ℝ) :
    ∫ p : ℝ × ℝ, (1-cos (θ*(p.2-p.1))) * (f p.1*f p.2) ∂volume.prod volume =
      (∫ x, f x)^2 - (∫ x, f x*cos (θ*x))^2 - (∫ x, f x*sin (θ*x))^2 := by
  let c x := f x * cos (θ*x)
  let s x := f x * sin (θ*x)
  have hc : Integrable c := hf.mul_bdd (by fun_prop) (Filter.Eventually.of_forall
    (fun x ↦ show ‖cos (θ*x)‖ ≤ 1 from abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩))
  have hs : Integrable s := hf.mul_bdd (by fun_prop) (Filter.Eventually.of_forall
    (fun x ↦ show ‖sin (θ*x)‖ ≤ 1 from abs_le.mpr ⟨neg_one_le_sin _, sin_le_one _⟩))
  have eqn (p : ℝ × ℝ) : (1 - cos (θ * (p.2-p.1))) * (f p.1*f p.2) =
      (f p.1*f p.2 - c p.1*c p.2) - s p.1*s p.2 := by
    dsimp [c,s]; rw [mul_sub,cos_sub]; ring
  simp_rw [eqn]
  have hsub : Integrable (fun p : ℝ × ℝ ↦ f p.1*f p.2 - c p.1*c p.2) (volume.prod volume) := (hf.mul_prod hf).sub (hc.mul_prod hc)
  rw [integral_sub hsub (hs.mul_prod hs),
    integral_sub (hf.mul_prod hf) (hc.mul_prod hc)]
  rw [integral_prod_mul f f, integral_prod_mul c c, integral_prod_mul s s]
  simp only [sq,c,s]

private theorem weighted_correlation_integral (f : ℝ → ℝ) (hf : Integrable f) (θ : ℝ) :
    Integrable (fun t ↦ (1-cos (θ*t)) * ∫ x, f x*f (x+t)) ∧
    (∫ t, (1-cos (θ*t)) * ∫ x, f x*f (x+t)) =
      (∫ x, f x)^2 - (∫ x, f x*cos (θ*x))^2 - (∫ x, f x*sin (θ*x))^2 := by
  let P (p : ℝ × ℝ) := (1-cos (θ*(p.2-p.1))) * (f p.1*f p.2)
  have hP : Integrable P (volume.prod volume) := (hf.mul_prod hf).bdd_mul
    (by fun_prop) (Filter.Eventually.of_forall (fun p ↦
      show ‖1-cos (θ*(p.2-p.1))‖ ≤ 2 from abs_le.mpr
        ⟨by linarith [cos_le_one (θ*(p.2-p.1))], by linarith [neg_one_le_cos (θ*(p.2-p.1))]⟩))
  let S := (MeasurableEquiv.shearAddRight ℝ)
  have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add _ _
  have hPS := hS.integrable_comp_of_integrable hP
  have he (t : ℝ) : (∫ x, (P ∘ S) (x,t)) = (1-cos (θ*t)) * ∫ x, f x*f (x+t) := by
    change (∫ x, (1-cos (θ*(x+t-x))) * (f x*f (x+t))) = _
    simp only [add_sub_cancel_left, integral_const_mul]
  constructor
  · simpa only [he] using hPS.integral_prod_right
  · calc
      _ = ∫ p, (P ∘ S) p ∂volume.prod volume := by
        rw [integral_prod_symm _ hPS]; simp only [he]
      _ = ∫ p, P p ∂volume.prod volume := hS.integral_comp' P
      _ = _ := weighted_pair_integral f hf θ

theorem interval_test_integral {θ : ℝ} (hθ : 0 < θ) :
    (∫ t in Icc (-1 : ℝ) 1, (1-cos (θ*t))) = 2*(1-sin θ / θ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t : ℝ ↦ cos (θ*t)) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_left _ hθ.ne', integral_cos]
  simp
  ring

noncomputable def correlation (f : ℝ → ℝ) (t : ℝ) := ∫ x, f x*f (x+t)

noncomputable def excess (f : ℝ → ℝ) (m t : ℝ) :=
  correlation f t - (Icc (-1 : ℝ) 1).indicator (fun _ ↦ m) t

theorem correlation_mass {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (correlation f) ∧ (∫ t, correlation f t) = (∫ x, f x)^2 := by
  let S := MeasurableEquiv.shearAddRight ℝ
  have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add _ _
  let P (p : ℝ × ℝ) := f p.1*f p.2
  have hP : Integrable P (volume.prod volume) := hf.mul_prod hf
  have hs := hS.integrable_comp_of_integrable hP
  refine ⟨hs.integral_prod_right, ?_⟩
  calc (∫ t, correlation f t) = ∫ p, (P ∘ S) p ∂volume.prod volume :=
         (integral_prod_symm _ hs).symm
       _ = ∫ p, P p ∂volume.prod volume := hS.integral_comp' P
       _ = _ := by rw [sq]; exact integral_prod_mul f f

theorem excess_nonneg {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) {m : ℝ}
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ correlation f t) :
    ∀ᵐ t, 0 ≤ excess f m t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfloor] with t ht
  by_cases h : t ∈ Icc (-1 : ℝ) 1
  · simpa [excess,h] using ht h
  · rw [excess,Set.indicator_of_notMem h,sub_zero,correlation]
    apply integral_nonneg
    exact fun x ↦ mul_nonneg (hnn x) (hnn (x+t))

theorem excess_mass {f : ℝ → ℝ} (hf : Integrable f) (hi : ∫ x, f x = 1) (m : ℝ) :
    Integrable (excess f m) ∧ (∫ t, excess f m t) = 1-2*m := by
  have hb : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ m)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  obtain ⟨hg,hm⟩ := correlation_mass hf
  refine ⟨hg.sub hb,?_⟩
  unfold excess
  rw [integral_sub hg hb,hm,hi,integral_indicator measurableSet_Icc,setIntegral_const]
  norm_num [smul_eq_mul]

/-- At every frequency the squared Fourier modulus and the residual cost
exhaust the same budget. -/
theorem fourier_budget {f : ℝ → ℝ} (hf : Integrable f) (hi : ∫ x, f x = 1)
    (m : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (∫ x, f x*cos (θ*x))^2 + (∫ x, f x*sin (θ*x))^2 +
      (∫ t, (1-cos (θ*t))*excess f m t) = 1-2*m+2*m*(sin θ/θ) := by
  let J := Icc (-1 : ℝ) 1
  let w (t : ℝ) := 1-cos (θ*t)
  have he (t : ℝ) : w t * excess f m t =
      w t * correlation f t - J.indicator (fun t ↦ m*w t) t := by
    change w t * (correlation f t - J.indicator (fun _ ↦ m) t) = _
    by_cases h : t ∈ J <;> simp [h]
    ring
  have hb : Integrable (J.indicator (fun t ↦ m*w t)) :=
    (show Continuous (fun t ↦ m*w t) by dsimp [w]; fun_prop).integrableOn_Icc.integrable_indicator measurableSet_Icc
  obtain ⟨hg,hm⟩ := weighted_correlation_integral f hf θ
  change _ + (∫ t, w t * excess f m t) = _
  simp_rw [he]
  have hw : Integrable (fun t ↦ w t * correlation f t) := hg
  rw [integral_sub hw hb,integral_indicator measurableSet_Icc,integral_const_mul,
    show (∫ t in J, w t) = _ from interval_test_integral hθ]
  change _ + ((∫ t, (1-cos (θ*t))* ∫ x, f x*f (x+t)) - _) = _
  rw [hm,hi]
  ring

theorem continuous_leech_test {f : ℝ → ℝ} (hf : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m θ : ℝ} (hθ : 0 < θ)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ ∫ x, f x*f (x+t)) :
    m * (2*(1-sin θ / θ)) ≤ 1 := by
  let J := Icc (-1 : ℝ) 1
  let F (t : ℝ) := (1-cos (θ*t)) * ∫ x, f x*f (x+t)
  obtain ⟨hF, hval⟩ := weighted_correlation_integral f hf θ
  have hnnF : ∀ t, 0 ≤ F t := fun t ↦ mul_nonneg (sub_nonneg.mpr (cos_le_one _))
    (integral_nonneg (fun x ↦ mul_nonneg (hnn x) (hnn _)))
  calc
    m * (2*(1 - sin θ / θ)) = ∫ t in J, m*(1-cos (θ*t)) := by
      rw [integral_const_mul, ← interval_test_integral hθ]
    _ ≤ ∫ t in J, F t := by
      have htest : Continuous (fun t : ℝ ↦ m*(1-cos (θ*t))) := by fun_prop
      apply integral_mono_ae htest.integrableOn_Icc hF.integrableOn
      filter_upwards [hfloor] with t ht
      exact (mul_comm m _).le.trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (cos_le_one _)))
    _ ≤ ∫ t, F t := setIntegral_le_integral hF (Filter.Eventually.of_forall hnnF)
    _ ≤ 1 := by rw [show (∫ t, F t) = _ from hval, hi]; nlinarith [sq_nonneg (∫ x, f x*cos (θ*x)), sq_nonneg (∫ x, f x*sin (θ*x))]

end DiffBases
