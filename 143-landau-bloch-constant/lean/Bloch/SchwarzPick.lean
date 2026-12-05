import Bloch.Normalize
import Mathlib.Analysis.Complex.Schwarz

open Complex Set Metric

namespace Bloch

private theorem shift_inverse {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    shift a (shift (-a) z) = z := by
  have hn : -a ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using ha
  have h1 := den_ne hn hz
  have h2 := den_ne ha (shift_mem hn hz)
  let D := 1 + starRingEnd ℂ (-a) * z
  have hnD : D ≠ 0 := h1
  unfold shift at *
  apply (div_eq_iff h2).mpr
  change a + (-a+z)/D = z*(1+starRingEnd ℂ a*((-a+z)/D))
  field_simp [hnD]
  dsimp [D]
  simp only [map_neg]
  ring

/-- Sharp radial bound on a disk automorphism with arbitrary complex center. -/
theorem norm_shift_le {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖shift a z‖ ≤ (‖a‖+‖z‖)/(1+‖a‖*‖z‖) := by
  have ah := mem_ball_zero_iff.mp ha
  have zh := mem_ball_zero_iff.mp hz
  have hd : 0 < 1+‖a‖*‖z‖ := by positivity
  have H := shift_defect ha hz
  have de := norm_pos_iff.mpr (den_ne ha hz)
  have tri : ‖1 + starRingEnd ℂ a * z‖ ≤ 1 + ‖a‖*‖z‖ := by
    simpa using norm_add_le (1 : ℂ) (starRingEnd ℂ a * z)
  have he : 0 ≤ (1-‖a‖^2)*(1-‖z‖^2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg a, norm_nonneg z]
  have hratio := div_le_div_of_nonneg_left he (sq_pos_of_pos de)
    (pow_le_pow_left₀ (norm_nonneg _) tri 2)
  rw [← H] at hratio
  rw [div_le_iff₀ (sq_pos_of_pos hd)] at hratio
  apply (le_div_iff₀ hd).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hratio]

/-- Schwarz–Pick modulus estimate at an arbitrary value of a holomorphic
disk map at zero. -/
theorem schwarzPick_modulus {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (‖F 0‖ + ‖z‖)/(1 + ‖F 0‖*‖z‖) := by
  let a := F 0
  let G (v : ℂ) := shift (-a) (F v)
  have ha : a ∈ ball (0 : ℂ) 1 := hm (mem_ball_self zero_lt_one)
  have hn : -a ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using ha
  have gmap : MapsTo G (ball 0 1) (ball 0 1) := fun _ h => shift_mem hn (hm h)
  have sd : DifferentiableOn ℂ (shift (-a)) (ball 0 1) :=
    fun _ hu => (shift_deriv hn hu).differentiableAt.differentiableWithinAt
  have gd : DifferentiableOn ℂ G (ball 0 1) := sd.comp hd hm
  have gz : G 0 = 0 := by simp [G, shift, a]
  have h := Complex.norm_le_norm_of_mapsTo_ball gd
    (gmap.mono_right ball_subset_closedBall) gz (mem_ball_zero_iff.mp hz)
  have H := norm_shift_le ha (gmap hz)
  change ‖shift a (shift (-a) (F z))‖ ≤ _ at H
  rw [shift_inverse ha (hm hz)] at H
  apply H.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha' := mem_ball_zero_iff.mp ha
  change (‖a‖+‖G z‖)*(1+‖a‖*‖z‖) ≤ (‖a‖+‖z‖)*(1+‖a‖*‖G z‖)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-‖a‖^2 by nlinarith [norm_nonneg a])]

end Bloch
