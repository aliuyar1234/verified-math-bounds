import DiffBases.SeedState
import DiffBases.WindowBalance

open Real Set MeasureTheory

namespace DiffBases

theorem circleWindow_abs_le (L t : ℝ) (c : AddCircle L) (y : ℝ) : ‖circleWindow L t c y‖ ≤ 1 := by
  unfold circleWindow window
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem translated_circleWindow_continuous (L t : ℝ) (c : AddCircle L) :
    Continuous (circleWindow L t c) := by unfold circleWindow window; fun_prop

theorem translated_difference_balance {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (m L r center : ℝ) (z : AddCircle L) :
    let μ := (densityLaw f).map (centeredCoordinate L center)
    (∫ x, ∫ y, circleWindow L r z (x-y) ∂μ ∂μ) =
      m*(∫ u in Icc (-1:ℝ) 1, circleWindow L r z u) + ∫ u, circleWindow L r z u*excess f m u := by
  let μ := densityLaw f
  let T := centeredCoordinate L center
  let ν := μ.map T
  let W := circleWindow L r z
  let J := Icc (-1:ℝ) 1
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have hT := centeredCoordinate_measurable L center
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hw := translated_circleWindow_continuous L r z
  have hW := circleWindow_abs_le L r z
  let G (p : ℝ×ℝ) := W (p.2-p.1)
  have hc : Continuous G := hw.comp (continuous_snd.sub continuous_fst)
  have hG : Integrable G (ν.prod ν) := (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ hW _)
  have heq (x y : ℝ) : W (T y-T x)=W (y-x) := by
    unfold W circleWindow
    simp only [AddCircle.coe_sub,T,centeredCoordinate_coe,sub_sub_sub_cancel_right]
  change (∫ x, ∫ y, W (x-y) ∂ν ∂ν) = _
  rw [← integral_prod_symm G hG]
  change (∫ p, G p ∂(μ.map T).prod (μ.map T)) = _
  rw [Measure.map_prod_map _ _ hT hT,integral_map (hT.prodMap hT).aemeasurable hc.aestronglyMeasurable]
  change (∫ p : ℝ×ℝ, W (T p.2-T p.1) ∂μ.prod μ)=_
  simp_rw [heq]
  rw [density_difference_law hf hint hnn hw.measurable hW]
  have hJ : MeasurableSet J := measurableSet_Icc
  have hMI : IntegrableOn W J volume :=
    (integrableOn_const measure_Icc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) J volume).mono'
      hw.aestronglyMeasurable (Filter.Eventually.of_forall hW)
  have hbase := (show IntegrableOn (fun u ↦ m*W u) J volume from hMI.const_mul m).integrable_indicator hJ
  have hE := (excess_mass hint hi m).1.bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hW)
  have add (u : ℝ) : W u*correlation f u = J.indicator (fun y ↦ m*W y) u + W u*excess f m u := by
    change _ = _ + W u*(correlation f u-J.indicator (fun _ ↦ m) u)
    by_cases h : u ∈ J <;> simp [h]; ring
  change (∫ u, W u*correlation f u) = _
  simp_rw [add]
  rw [integral_add hbase hE,integral_indicator hJ,integral_const_mul]

/-- At every translate the same centered seed can be used again at a
larger radius. Both uses charge the same original excess measure. -/
theorem seed_convolution_charge {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (m L center : ℝ) {r p t ρ e : ℝ}
    (S : SeedState ((densityLaw f).map (centeredCoordinate L center)) r p)
    (ht : 0 < t) (hρ : 0 < ρ) (hsize : t^2+S.variance ≤ ρ^2)
    (he : e ≤ S.mass*t^2/ρ^2) (z : AddCircle L) :
    e*(∫ x, circleWindow L t z x ∂(densityLaw f).map (centeredCoordinate L center)) ≤
      m*(∫ u in Icc (-1:ℝ) 1, circleWindow L ρ z u) + ∫ u, circleWindow L ρ z u*excess f m u := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L center)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L center).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure S.law := S.probability
  have H := circle_reflected_convolution ht hρ S.mass_pos.le ν S.law S.dominated S.first_integrable
    S.second_integrable S.centered (by rwa [← S.variance_eq]) z
  have hp : 0 ≤ ∫ x, circleWindow L t z x ∂ν := integral_nonneg (fun _ ↦ le_max_left _ _)
  rw [← translated_difference_balance hf hint hnn hi m L ρ center z]
  exact (mul_le_mul_of_nonneg_right (by simpa [mul_div_assoc] using he) hp).trans H

end DiffBases
