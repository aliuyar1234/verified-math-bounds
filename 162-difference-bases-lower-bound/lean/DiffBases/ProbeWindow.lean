import DiffBases.ReplaySoundness

open MeasureTheory Real

namespace DiffBases.Certificate

/-- A point beyond the seed sees either a uniformly short window or a seed
sample at distance at least g. Charging the latter by its squared distance
gives the Markov term before integration. -/
theorem pointwise_seed_tail {L t r g : ℝ} (ht : 0 < t) (hg : 0 < g) (hgr : g ≤ r)
    (y : AddCircle L) (hy : r ≤ ‖y‖) (z : ℝ) :
    circleWindow L t y z ≤ window t (r-g)+z^2/g^2 := by
  by_cases hh : |z| ≤ g
  · have hnorm : ‖(z:AddCircle L)‖ ≤ |z| := QuotientAddGroup.norm_mk_le_norm
    have hgap : r-g ≤ ‖y-(z:AddCircle L)‖ := by linarith [norm_sub_norm_le y (z:AddCircle L)]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hgr) hgap 2
    have hh' : circleWindow L t y z ≤ window t (r-g) :=
      max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right hs (sq_nonneg t)) _)
    linarith [show 0 ≤ z^2/g^2 by positivity]
  · have H := pow_le_pow_left₀ hg.le (le_of_not_ge hh) 2
    rw [sq_abs] at H
    have hz := (one_le_div (sq_pos_of_pos hg)).mpr H
    have hb : circleWindow L t y z ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    linarith [show 0 ≤ window t (r-g) from le_max_left _ _]

private theorem circleWindow_int {L : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) (c : AddCircle L) :
    Integrable (circleWindow L t c) μ := by
  apply (integrable_const (1:ℝ)).mono' (by unfold circleWindow window; fun_prop)
  filter_upwards with z
  rw [circleWindow,window,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem probe_seed_tail {L t r g : ℝ} (ht : 0 < t) (hg : 0 < g) (hgr : g ≤ r)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : Integrable (fun z : ℝ ↦ z^2) μ)
    (y : AddCircle L) (hy : r ≤ ‖y‖) :
    (∫ z, circleWindow L t y z ∂μ) ≤ window t (r-g)+(∫ z, z^2 ∂μ)/g^2 := by
  have H := integral_mono (circleWindow_int μ t y)
    ((integrable_const (window t (r-g))).add (h2.div_const (g^2))) (pointwise_seed_tail ht hg hgr y hy)
  simp only [Pi.add_apply,integral_add (integrable_const _) (h2.div_const _),integral_div,
    integral_const,probReal_univ,one_smul] at H
  exact H

theorem probe_peak_small {L t r : ℝ} (ht : 0 < t) (htr : t ≤ r)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (c : AddCircle L) :
    (∫ z, circleWindow L t c z ∂μ) ≤ ∫ z, circleWindow L r c z ∂μ := by
  apply integral_mono (circleWindow_int _ _ _) (circleWindow_int _ _ _)
  intro z
  apply max_le_max_left
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le htr 2)

theorem probe_peak_large {L t r : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (c : AddCircle L) :
    (∫ z, circleWindow L t c z ∂μ) ≤ (r^2/t^2)*(∫ z, circleWindow L r c z ∂μ) +
      (1-r^2/t^2)*μ.real {z : ℝ | ‖c-(z:AddCircle L)‖ ≤ t} := by
  let S := {z : ℝ | ‖c-(z:AddCircle L)‖ ≤ t}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hS : Integrable (S.indicator (fun _ : ℝ ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator hm
  let lam := r^2/t^2
  have hp (z : ℝ) : circleWindow L t c z ≤ lam*circleWindow L r c z +
      (1-lam)*S.indicator (fun _ ↦ (1:ℝ)) z := by
    simpa [circleWindow,S,Set.indicator,lam,abs_of_nonneg (norm_nonneg _)] using
      probe_interpolation (z:=‖c-(z:AddCircle L)‖) hr hrt
  have H := integral_mono (circleWindow_int _ _ _) (((circleWindow_int μ r c).const_mul lam).add (hS.const_mul (1-lam))) hp
  simp only [Pi.add_apply] at H
  rw [integral_add ((circleWindow_int μ r c).const_mul lam) (hS.const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at H
  exact H

end DiffBases.Certificate
