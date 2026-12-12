module

public import Track175.Rotation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

noncomputable section
namespace Track175.Rotation

open MeasureTheory Metric Set Real Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

def axis : Space := WithLp.toLp 2 ![1,0,0]

theorem norm_axis : ‖axis‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [axis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

def radialMean (f : Space → ℝ) (r : ℝ) := mean f (r • axis)

theorem radialMean_norm (f : Space → ℝ) (x : Space) : radialMean f ‖x‖ = mean f x :=
  radial_mean _ (by rw [norm_smul,norm_axis,Real.norm_eq_abs,abs_norm,mul_one])

theorem continuous_mean {f : Space → ℝ} (hc : Continuous f) : Continuous (mean f) := by
  have hh : Continuous (Function.uncurry (fun x g => f (action g x))) :=
    hc.comp (action_continuous.comp continuous_swap)
  unfold mean
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := law) hh isCompact_univ)

theorem continuous_radialMean {f : Space → ℝ} (hc : Continuous f) :
    Continuous (radialMean f) :=
  (continuous_mean hc).comp (continuous_id.smul continuous_const)

theorem preserve_ball (f : Space → ℝ) (r : ℝ) (g : Group3) :
    (∫ x in ball (0:Space) r, f (action g x)) = ∫ x in ball (0:Space) r, f x := by
  let F := (ball (0:Space) r).indicator f
  have he := (action g).measurePreserving.integral_comp
    (action g).toMeasurableEquiv.measurableEmbedding F
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with x
  simp [F, indicator, mem_ball]

theorem average_ball {f : Space → ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1) (r : ℝ) :
    (∫ x in ball (0:Space) r, mean f x) = ∫ x in ball (0:Space) r, f x := by
  let μ : Measure Space := volume.restrict (ball (0:Space) r)
  have : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict (ball (0:Space) r) by rfl, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hh : Continuous (Function.uncurry (fun x g => f (action g x))) :=
    hc.comp (action_continuous.comp continuous_swap)
  have hi : Integrable (Function.uncurry (fun x g => f (action g x))) (μ.prod law) :=
    (integrable_const (1:ℝ)).mono' hh.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  unfold mean
  rw [integral_integral_swap hi]
  simp_rw [μ, preserve_ball]
  simp

def area : ℝ := 3 * volume.real (ball (0:Space) 1)

theorem radial_ball (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:Space) r, f ‖x‖) = area * ∫ s in (0:ℝ)..r, s^2 * f s := by
  have he := integral_fun_norm_addHaar (volume : Measure Space) ((Iio r).indicator f)
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [hdim] at he
  have hl : (fun x : Space => (Iio r).indicator f ‖x‖) =
      (ball (0:Space) r).indicator (fun x => f ‖x‖) := by
    funext x; simp [indicator,mem_ball]
  have hs : (fun s : ℝ => s^(3-1:ℕ) • (Iio r).indicator f s) =
      (Iio r).indicator (fun s => s^2 * f s) := by
    funext s; by_cases h : s < r <;> simp [h,indicator]
  rw [hl, integral_indicator measurableSet_ball, hs, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio] at he
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,he,area]
  simp [smul_eq_mul, nsmul_eq_mul]; ring

theorem radial_deriv {f : Space → ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => ∫ x in ball (0:Space) t, f x) (area * (r^2 * radialMean f r)) r := by
  have hh : Continuous (fun t => t^2 * radialMean f t) :=
    (continuous_id.pow 2).mul (continuous_radialMean hc)
  have hd := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 r)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  refine (hd.const_mul area).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  rw [← average_ball hc hb, ← radial_ball _ ht]
  simp_rw [radialMean_norm]

theorem area_eq : area = 4*π := by
  have he := (radial_deriv (f := fun x => cos ⟪(0:Space),x⟫)
    (by fun_prop) (fun _ => abs_cos_le_one _) zero_lt_one).unique (ballWave_deriv 0 zero_lt_one)
  simpa [radialMean, mean] using he

theorem wave_average (w v : Space) :
    (∫ g, cos ⟪w, action g v⟫ ∂law) = sinc (‖w‖*‖v‖) := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have he := (radial_deriv (f := fun x => cos ⟪w,x⟫)
    (by fun_prop) (fun _ => abs_cos_le_one _) hp).unique (ballWave_deriv w hp)
  rw [area_eq,radialMean_norm,← mul_assoc] at he
  exact mul_left_cancel₀ (by positivity : 4*π*‖v‖^2 ≠ 0) he

end Track175.Rotation

noncomputable section
namespace Track175.Rotation

open MeasureTheory Metric Set Real Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem pair_mean {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (v : Space) :
    mean (correlation p A) v = radial p A ‖v‖ := by
  let F : Mode → Group3 → ℝ :=
    fun n g => weight A n * cos ⟪waveVector p n,action g v⟫
  have hc (n : Mode) : Continuous (F n) :=
    continuous_const.mul (continuous_cos.comp (continuous_const.inner (orbit v)))
  have hi (n : Mode) : Integrable (F n) law :=
    (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun n => ∫ g, ‖F n g‖ ∂law) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun g => norm_nonneg _)
      ?_ (weight_sum hA hd).summable
    intro n
    calc
      _ ≤ ∫ _g, weight A n ∂law := by
        apply integral_mono (hi n).norm (integrable_const _)
        intro g
        simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg A n)]
        exact mul_le_of_le_one_right (weight_nonneg A n) (abs_cos_le_one _)
      _ = _ := by simp
  have h := (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq
  simp only [F,integral_const_mul,wave_average] at h
  exact h.symm

end Track175.Rotation
