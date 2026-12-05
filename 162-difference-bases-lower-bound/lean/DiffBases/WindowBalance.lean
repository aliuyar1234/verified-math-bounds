import DiffBases.CircleWindow
import DiffBases.DensityMeasure

open MeasureTheory Set Real

namespace DiffBases

private theorem window_vanishes {z t : ℝ} (ht : 0 < t) (hz : t ≤ |z|) : window t z = 0 := by
  have hh := pow_le_pow_left₀ ht.le hz 2
  rw [sq_abs] at hh
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos ht)).mpr hh))

/-- The window centered at zero sees only one copy of the baseline interval. -/
theorem baseline_window_unfold {L t z d : ℝ} (ht : 0 < t) (hL : d+t ≤ L)
    (hz : |z| ≤ d) : circleWindow L t 0 z = window t z := by
  have hpos : 0 < L := by linarith [abs_nonneg z]
  simp only [circleWindow, zero_sub, norm_neg]
  by_cases h : |z| ≤ L/2
  · have H := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=z) hpos.ne').mpr (by simpa [abs_of_pos hpos] using h)
    simp [window,H]
  · have htz : t ≤ |z| := by linarith [not_le.mp h]
    rw [window_vanishes ht htz,AddCircle.norm_eq]
    apply window_vanishes ht
    rw [abs_abs]
    let n := round (L⁻¹*z)
    by_cases hn : n = 0
    · change t ≤ |z-(n:ℝ)*L|
      simpa [hn] using htz
    · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| by have hp := abs_pos.mpr hn; omega)
      have htri := abs_sub_abs_le_abs_sub ((n:ℝ)*L) z
      rw [abs_mul,abs_of_pos hpos,abs_sub_comm ((n:ℝ)*L) z] at htri
      change t ≤ |z-(n:ℝ)*L|
      nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]

theorem baseline_window_integral {L t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hL : 1+t ≤ L) :
    (∫ z in Icc (-1:ℝ) 1, circleWindow L t 0 z) = 4*t/3 := by
  let J := Icc (-t) t
  let F (z : ℝ) := 1-z^2/t^2
  have hJ : J ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by linarith) ht1
  have hfun (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
      circleWindow L t 0 z = J.indicator F z := by
    rw [baseline_window_unfold ht hL (abs_le.mpr hz)]
    by_cases h : z ∈ J
    · rw [indicator_of_mem h]
      have hsq := pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr h) 2
      rw [sq_abs] at hsq
      exact max_eq_right (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos ht)).mpr hsq))
    · rw [indicator_of_notMem h]
      exact window_vanishes ht (le_of_not_ge (fun h' ↦ h (abs_le.mp h')))
  rw [setIntegral_congr_fun measurableSet_Icc hfun, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr hJ, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  unfold F
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ ↦ x^2/t^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_div,integral_pow,intervalIntegral.integral_const]
  simp only [Nat.reduceAdd,smul_eq_mul,Nat.cast_ofNat]
  field_simp
  ring

/-- Recover the exact baseline from the pair integral and the remaining lag mass. -/
theorem mean_window_balance {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (m : ℝ) {L t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hL : 1+t ≤ L) :
    1-2*m+4*m*t/3 =
      (∫ p : ℝ×ℝ, circleWindow L t 0 (p.2-p.1) ∂(densityLaw f).prod (densityLaw f)) +
      ∫ z, (1-circleWindow L t 0 z)*excess f m z := by
  let W := circleWindow L t 0
  let J := Icc (-1:ℝ) 1
  have hw : Continuous W := by unfold W circleWindow window; fun_prop
  have hW (z : ℝ) : ‖W z‖ ≤ 1 := by
    unfold W circleWindow window
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  rw [density_difference_law hf hint hnn hw.measurable hW]
  obtain ⟨he,hm⟩ := excess_mass hint hi m
  have hG := (correlation_mass hint).1.bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hW)
  have hH := he.bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hW)
  have hbase : Integrable (J.indicator (fun z ↦ m*W z)) :=
    (continuous_const.mul hw).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have h1 (z : ℝ) : (1-W z)*excess f m z = excess f m z - W z*excess f m z := by ring
  have h2 (z : ℝ) : W z*excess f m z = W z*correlation f z - J.indicator (fun z ↦ m*W z) z := by
    change W z*(correlation f z - J.indicator (fun _ ↦ m) z) = _
    by_cases h : z ∈ J <;> simp [h]
    ring
  change _ = (∫ z, W z*correlation f z) + ∫ z, (1-W z)*excess f m z
  simp_rw [h1]
  rw [integral_sub he hH,hm]
  simp_rw [h2]
  rw [integral_sub hG hbase,integral_indicator measurableSet_Icc,integral_const_mul,
    show (∫ z in J, W z) = 4*t/3 from baseline_window_integral ht ht1 hL]
  ring

end DiffBases
