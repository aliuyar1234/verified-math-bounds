module

public import Track175.Density
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-! Average a plane wave by slicing a ball perpendicular to its frequency.
Differentiation in the radius gives the spherical multiplier, including
the constant mode. This avoids any choice of surface coordinates. -/
noncomputable section
namespace Track175
open Set MeasureTheory Metric Real
open scoped ENNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Split := WithLp 2 (ℝ × Plane)

theorem aligned (w : Space) :
    ∃ L : Split ≃ₗᵢ[ℝ] Space, L (WithLp.toLp 2 (‖w‖, (0 : Plane))) = w := by
  have hd : Module.finrank ℝ Split = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq, Module.finrank_prod]
    simp [Plane]
  let e : Split ≃ₗᵢ[ℝ] Space := ((stdOrthonormalBasis ℝ Split).reindex (finCongr hd)).repr
  let v : Split := WithLp.toLp 2 (‖w‖, (0 : Plane))
  have hn : ‖e v‖ = ‖w‖ := by
    rw [e.norm_map, WithLp.prod_norm_eq_of_L2]
    change √(‖(‖w‖ : ℝ)‖^2 + ‖(0 : Plane)‖^2) = ‖w‖
    simp
  exact ⟨e.trans (ℝ ∙ (e v - w))ᗮ.reflection, Submodule.reflection_sub hn⟩

def ballWave (w : Space) (r : ℝ) : ℝ := ∫ x in ball (0 : Space) r, cos ⟪w,x⟫

theorem wave_integrable (w : Space) (r : ℝ) :
    IntegrableOn (fun x => cos ⟪w,x⟫) (ball (0 : Space) r) := by
  have hc : Continuous (fun x => cos ⟪w,x⟫) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) r)).mono_set
    ball_subset_closedBall

theorem disk_slice (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : Plane, (ball (0 : Split) r).indicator
      (fun z => cos (t * z.ofLp.1)) (WithLp.toLp 2 (u, y))) =
      (Ioo (-r) r).indicator (fun s => π * ((r^2 - s^2) * cos (t*s))) u := by
  have he : (fun y : Plane => (ball (0 : Split) r).indicator
      (fun z => cos (t * z.ofLp.1)) (WithLp.toLp 2 (u, y))) =
      (ball (0 : Plane) (√(r^2-u^2))).indicator (fun _ => cos (t*u)) := by
    funext y
    have hm : WithLp.toLp 2 (u,y) ∈ ball (0 : Split) r ↔
        y ∈ ball (0 : Plane) (√(r^2-u^2)) := by
      rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
        WithLp.prod_norm_sq_eq_of_L2, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
      change ‖u‖^2 + ‖y‖^2 < r^2 ↔ _
      rw [Real.norm_eq_abs, sq_abs]
      constructor <;> intro h <;> linarith
    by_cases hz : y ∈ ball (0 : Plane) (√(r^2-u^2))
    · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (mt hm.mp hz), indicator_of_notMem hz]
  rw [he, integral_indicator measurableSet_ball, setIntegral_const, measureReal_def,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sqrt_nonneg _), ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]
  by_cases hu : u ∈ Ioo (-r) r
  · rw [indicator_of_mem hu, sq_sqrt (by nlinarith [hu.1, hu.2])]
    ring
  · have hs : r^2-u^2 ≤ 0 := by
      simp only [mem_Ioo, not_and, not_lt] at hu
      rcases le_or_gt u (-r) with hl | hl
      · nlinarith
      · nlinarith [hu hl]
    simp [hu, sqrt_eq_zero_of_nonpos hs]

theorem ballWave_eq (w : Space) {r : ℝ} (hr : 0 < r) :
    ballWave w r = ∫ s in (-r)..r, π * ((r^2 - s^2) * cos (‖w‖*s)) := by
  obtain ⟨L, hL⟩ := aligned w
  let F : Space → ℝ := (ball 0 r).indicator fun x => cos ⟪w,x⟫
  let T := (MeasurableEquiv.toLp 2 (ℝ × Plane)).trans L.toMeasurableEquiv
  have hT : MeasurePreserving T volume volume :=
    L.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)
  have hi : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr (wave_integrable w r)
  have hi' := (hT.integrable_comp_emb T.measurableEmbedding).mpr hi
  have he : ballWave w r = ∫ x, (F ∘ T) x := by
    exact (integral_indicator measurableSet_ball).symm.trans
      (hT.integral_comp T.measurableEmbedding F).symm
  rw [he, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hi'
  rw [integral_prod _ hi', intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  rw [← disk_slice ‖w‖ u hr]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change (ball (0 : Space) r).indicator (fun x => cos ⟪w,x⟫)
    (L (WithLp.toLp 2 (u,y))) = _
  have hu : ∀ z, ⟪w,L z⟫ = ‖w‖ * z.ofLp.1 := by
    intro z
    calc
      _ = ⟪L (WithLp.toLp 2 (‖w‖, (0 : Plane))),L z⟫ := by rw [hL]
      _ = _ := by rw [L.inner_map_map, WithLp.prod_inner_apply]; simp [mul_comm]
  simp only [indicator, mem_ball, dist_zero_right, L.norm_map, hu]

end Track175
