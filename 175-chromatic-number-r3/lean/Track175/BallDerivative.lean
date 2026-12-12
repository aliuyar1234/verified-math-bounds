module

public import Track175.Ball

@[expose] public section

noncomputable section
namespace Track175
open Set MeasureTheory Metric Real Filter Topology
open scoped RealInnerProductSpace

theorem symmetric_deriv {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (fun t => ∫ s in (-t)..t, f s) (f r + f (-r)) r := by
  have hd : ∀ a : ℝ, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f a) a :=
    fun a => intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h := (hd r).sub ((hd (-r)).comp r (hasDerivAt_id' r).neg)
  simp only [mul_neg, mul_one, sub_neg_eq_add, Function.comp_def] at h
  convert h using 1
  funext t
  simp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-t) 0) (hf.intervalIntegrable 0 t),
    intervalIntegral.integral_symm (-t) 0]
  ring

theorem cos_average (k : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ s in (-r)..r, cos (k*s)) = 2*r*sinc (k*r) := by
  by_cases hk : k = 0
  · simp [hk]; ring
  rw [intervalIntegral.integral_comp_mul_left cos hk, integral_cos, mul_neg,
    sin_neg, sinc_of_ne_zero (mul_ne_zero hk hr.ne'), smul_eq_mul]
  field_simp
  ring

theorem ballWave_deriv (w : Space) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ballWave w) (4*π*r^2*sinc (‖w‖*r)) r := by
  let f := fun s : ℝ => cos (‖w‖*s)
  let g := fun s : ℝ => s^2 * f s
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := (continuous_id.pow 2).mul hf
  have h := ((((hasDerivAt_id' r).pow 2).mul (symmetric_deriv hf r)).sub
    (symmetric_deriv hg r)).const_mul π
  have ht : (∫ s in (-r)..r, f s) = 2*r*sinc (‖w‖*r) := cos_average _ hr
  rw [ht] at h
  have hs : HasDerivAt (fun t : ℝ =>
      π * (t^2 * (∫ s in (-t)..t, f s) - ∫ s in (-t)..t, g s))
      (4*π*r^2*sinc (‖w‖*r)) r := by
    convert h using 1
    dsimp [g]
    ring
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht'
  rw [ballWave_eq w ht', intervalIntegral.integral_const_mul]
  simp_rw [sub_mul]
  have hh : Continuous (fun x => t^2 * f x) := continuous_const.mul hf
  change π * (∫ x in (-t)..t, t^2 * f x - g x) = _
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem radius_sinc_deriv (k r : ℝ) :
    HasDerivAt (fun s => s * sinc (k*s)) (cos (k*r)) r := by
  by_cases hk : k = 0
  · simpa [hk] using hasDerivAt_id' r
  have h : (fun s => s * sinc (k*s)) = fun s => sin (k*s) / k := by
    funext s
    by_cases hs : s = 0
    · simp [hs]
    rw [sinc_of_ne_zero (mul_ne_zero hk hs)]
    field_simp
  rw [h]
  simpa [hk] using (((hasDerivAt_id' r).const_mul k).sin.div_const k)

end Track175
