module

public import Track175.ShellKernel
public import Track175.ZonalPoly

@[expose] public section

/-! Continuity in the direction follows from the translated indicator
overlap. The original periodic indicator need only be measurable. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Topology
set_option maxHeartbeats 1500000
variable {A : Set Torus} {p : ℝ}

theorem continuous_radial (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    Continuous (radial p A) := by
  refine continuous_tsum ?_ (weight_sum hA hd).summable ?_
  · intro i
    exact continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))
  · intro i x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (abs_sinc_le_one _)

theorem triple_diff (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u v w : Space) :
    triple p A u v + radial p A ‖w-v‖ ≤ triple p A u w + 1 := by
  rw [← pair hA hd p v w, ← single hA hd p v]
  unfold triple joint E
  have hh (y : Space) := ((good hA p 0).mul ((good hA p u).mul (good hA p y))).integrable
  rw [← add_div,← add_div,← integral_add (hh v) ((good hA p v).mul (good hA p w)).integrable,
    ← integral_add (hh w) (good hA p v).integrable]
  apply div_le_div_of_nonneg_right _ hd.le
  apply integral_mono ((hh v).add ((good hA p v).mul (good hA p w)).integrable)
    ((hh w).add (good hA p v).integrable)
  intro s
  simp only [Pi.add_apply,Pi.mul_apply,X]
  split_ifs <;> norm_num

theorem triple_diff_abs (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u v w : Space) :
    |triple p A u v - triple p A u w| ≤ 1 - radial p A ‖w-v‖ := by
  have h := triple_diff hA hd p u v w
  have h' := triple_diff hA hd p u w v
  rw [norm_sub_rev] at h'
  rw [abs_le]
  constructor <;> linarith

theorem continuous_triple (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    Continuous (triple p A u) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun v => 1 - radial p A ‖w-v‖) :=
    continuous_const.sub ((continuous_radial hA hd p).comp (continuous_const.sub continuous_id).norm)
  have he : radial p A 0 = 1 := by
    simpa only [radial,mul_zero,sinc_zero,mul_one] using (weight_sum hA hd).tsum_eq
  have hu : Tendsto (fun v => 1 - radial p A ‖w-v‖) (𝓝 w) (𝓝 0) := by
    simpa only [sub_self,norm_zero,he] using hc.tendsto w
  refine squeeze_zero (fun v => norm_nonneg _) ?_ hu
  intro v
  rw [Real.norm_eq_abs]
  exact triple_diff_abs hA hd p u v w

end Track175.Occupation
