import Polya.UniversalImprovement
import Polya.FrequencyIntegral

noncomputable section
namespace Polya
open Set MeasureTheory Filter

theorem signed_pointwise {r f p E a b t : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (o : R1.Occupation r f p E) :
    f*(a-r^2-(b-t)*p^2-t*r*p) ≤ radialValue a b r t := by
  obtain ⟨_,_,_,hm⟩ := envelope_attains a b r t hr hr1
  have p2 := o.energy.trans o.atMostUnitEnergy
  have hp : p ∈ Icc (-1:ℝ) 1 := ⟨by nlinarith [sq_nonneg (p+1)],by nlinarith [sq_nonneg (p-1)]⟩
  have den : 0 < 1+r^2-2*r*p := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr1),mul_nonneg hr.le (sub_nonneg.mpr hp.2)]
  have cap : f ≤ occupationOne r p := by
    apply (le_div_iff₀ den).mpr
    nlinarith only [o.gram,mul_le_mul_of_nonneg_left o.atMostUnitEnergy (sub_nonneg.mpr o.atMostOne)]
  by_cases pos : 0 ≤ a-r^2-(b-t)*p^2-t*r*p
  · apply (mul_le_mul_of_nonneg_right cap pos).trans
    convert hm p hp using 1
    unfold oldScore perturbSlope
    ring
  · apply (mul_nonpos_of_nonneg_of_nonpos o.nonneg (le_of_not_ge pos)).trans
    simpa [oldScore,perturbSlope,occupationOne] using hm 1 (by constructor <;> norm_num)

private theorem signed_radial_integrable {n : ℕ} {a b t : ℝ} (ha : 1 ≤ a)
    (hb : 0 ≤ b) (ht : |t| ≤ 1) :
    IntegrableOn (fun r : ℝ => r^(n-1)*radialValue a b r t) (Ioi 0) := by
  let L := a+4
  let D := regularInterval L
  let F := fun r : ℝ => r^(n-1)*radialValue a b r t
  have md : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (show D ⊆ Ioo 0 L from diff_subset)))
  have iw : IntegrableOn F D := by
    have hc : ContinuousOn F D := (continuousOn_id.pow _).mul (continuousOn_radialValue a b t L)
    apply (integrable_const (μ := volume.restrict D) (L^(n-1)*(a+(1+L)))).mono' (hc.aestronglyMeasurable md)
    filter_upwards [ae_restrict_mem (μ := volume) md] with r h
    have ov := old_bounds (a:=a) (b:=b) (by linarith) hb h.1.1 h.2
    have pert := radial_lipschitz a b h.1.1 h.2 0 t
    rw [sub_zero] at pert
    have bd : |radialValue a b r t| ≤ a+(1+L) := by
      have hh := (abs_le.mp pert)
      have th := mul_le_mul_of_nonneg_right ht (by linarith [h.1.1] : 0 ≤ 1+r)
      exact abs_le.mpr ⟨by linarith [h.1.2],by linarith [h.1.2]⟩
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg h.1.1.le _)]
    exact mul_le_mul (pow_le_pow_left₀ h.1.1.le h.1.2.le _) bd (abs_nonneg _) (by positivity)
  have he : F =ᵐ[volume.restrict (Ioi 0)] D.indicator F := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with r hr h1
    by_cases h : r ∈ D
    · simp [h]
    · have hL : L ≤ r := le_of_not_gt fun h' => h ⟨⟨hr,h'⟩,h1⟩
      simp [h,F,radial_cutoff ha hb ht hL]
  exact ((iw.integrable_indicator md).restrict).congr he.symm

theorem signed_frequency_integral {n : ℕ} (hn : 0<n) {a b t : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : |t| ≤ 1)
    (Y : Frequency n → ℝ) (hi : Integrable Y)
    (hle : ∀ ξ, 0<‖ξ‖ → ‖ξ‖≠1 → Y ξ ≤ radialValue a b ‖ξ‖ t) :
    (∫ ξ, Y ξ) ≤ volume.real (Metric.ball (0 : Frequency n) 1)*novemberJ n a b t := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hd : Module.finrank ℝ (Frequency n) = n := by simp [Frequency]
  let rad := fun r => radialValue a b r t
  have igr : Integrable (fun ξ : Frequency n => radialValue a b ‖ξ‖ t) := by
    change Integrable (fun ξ : Frequency n => rad ‖ξ‖)
    rw [integrable_fun_norm_addHaar,hd]
    simpa [smul_eq_mul] using signed_radial_integrable (n:=n) ha hb ht
  apply (integral_mono_ae hi igr ?_).trans_eq
  · change (∫ ξ : Frequency n, rad ‖ξ‖) = _
    rw [integral_fun_norm_addHaar,hd,nsmul_eq_mul,smul_eq_mul]
    dsimp only [rad]
    unfold novemberJ
    simp_rw [mul_assoc (n:ℝ),integral_const_mul,smul_eq_mul]
    ring
  · have hs : ∀ᵐ ξ : Frequency n, ξ ∉ Metric.sphere 0 1 :=
      (ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using Measure.addHaar_sphere volume (0 : Frequency n) 1))
    filter_upwards [Measure.ae_ne volume (0 : Frequency n),hs] with ξ h0 h1
    exact hle ξ (norm_pos_iff.mpr h0) (by simpa [Metric.mem_sphere,dist_zero_right] using h1)

end Polya

