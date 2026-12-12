module

public import Track175.FunkHecke
public import Track175.PhaseMoment

@[expose] public section

/-! Degree-by-degree spherical Bessel product formula. -/
noncomputable section
namespace Track175.Rotation
open Legendre Bessel MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem plane_degree (n : ℕ) (u v : ℝ) (g : Group3) :
    (∫ h, P (height h) n * cos (u-v*⟪north h,north g⟫) ∂law) =
      phase n u * j n v * P (height g) n := by
  let f (z : ℝ) := cos (u-v*z)
  have he := funk_hecke (f := f) (by unfold f; fun_prop) n (north_unit g) norm_axis
  rw [real_inner_comm axis (north g),corr_comm] at he
  change corr (leg n) f axis (north g) =
    (∫ k, P (coord axis axis k) n * cos (u-v*coord axis axis k) ∂law) * P (height g) n at he
  rw [cosine_shifted] at he
  refine Eq.trans ?_ he
  rw [corr]
  apply integral_congr_ae
  filter_upwards with h
  rw [real_inner_comm (north g) (north h)]
  rfl

theorem plane_wave (r s : ℝ) (h : Group3) :
    sinc ‖r • axis - s • north h‖ =
      ∫ g, cos (r * height g - s * ⟪north h,north g⟫) ∂law := by
  have he := wave_average (r • axis - s • north h) axis
  simp only [norm_axis,mul_one,inner_sub_left,real_inner_smul_left] at he
  exact he.symm

theorem addition_moment (r s : ℝ) (n : ℕ) :
    (∫ h, P (height h) n * sinc ‖r • axis - s • north h‖ ∂law) = j n r * j n s := by
  let H (h g : Group3) :=
    P (height h) n * cos (r * height g - s * ⟪north h,north g⟫)
  have hc : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H
    exact ((continuous_P n).comp (height_cont.comp continuous_fst)).mul
      (continuous_cos.comp ((continuous_const.mul (height_cont.comp continuous_snd)).sub
        (continuous_const.mul ((north_cont.comp continuous_fst).inner
          (north_cont.comp continuous_snd)))))
  have he (h : Group3) : P (height h) n * sinc ‖r • axis - s • north h‖ =
      ∫ g, H h g ∂law := by
    unfold H
    rw [plane_wave,integral_const_mul]
  simp_rw [he]
  rw [swap_cont hc]
  have hi (g : Group3) : (∫ h, H h g ∂law) = integrand r n (coord axis axis g) * j n s := by
    unfold H
    rw [plane_degree,integrand,height]
    ring
  simp_rw [hi]
  rw [integral_mul_const,bessel_average norm_axis norm_axis]

end Track175.Rotation
