module

public import Track175.PlaneDegree
public import Track175.ShellContinuity
public import Track175.Derivative

@[expose] public section

/-! The exact full-shell coefficient, with no truncation of the torus
spectrum. The argument works for all real radii. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Legendre Bessel
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
variable {A : Set Torus} {p : ℝ}

def fullEnergy (p : ℝ) (A : Set Torus) (r s : ℝ) (l : ℕ) :=
  ∑' n, weight A n * kernel (r*radius p n) (s*radius p n) l

def angular (K : Space → Space → ℝ) (r s : ℝ) (l : ℕ) :=
  (2*l+1:ℝ) * ∫ g, P (height g) l * K (r • axis) (s • north g) ∂law

def total (p : ℝ) (A : Set Torus) (u v : Space) := radial p A ‖u-v‖

theorem single_mode (r s : ℝ) (p : ℝ) (n : Mode) (l : ℕ) :
    (∫ g, P (height g) l * sinc (radius p n * ‖r • axis - s • north g‖) ∂law) =
      j l (r*radius p n) * j l (s*radius p n) := by
  have he (g : Group3) : radius p n * ‖r • axis - s • north g‖ =
      ‖(r * radius p n) • axis - (s * radius p n) • north g‖ := by
    rw [mul_comm r _,mul_comm s _,mul_smul,mul_smul,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ radius p n by exact norm_nonneg _)]
  simp_rw [he]
  exact addition_moment _ _ _

theorem full_energy (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l : ℕ) :
    angular (total p A) r s l = fullEnergy p A r s l := by
  let d (g : Group3) := ‖r • axis - s • north g‖
  let H (n : Mode) (g : Group3) := weight A n * (P (height g) l * sinc (radius p n * d g))
  have hc : Continuous d := by
    have hn := north_cont
    unfold d
    fun_prop
  have hi (n : Mode) : Integrable (H n) law :=
    int_law (continuous_const.mul (((continuous_P l).comp height_cont).mul
      (continuous_sinc.comp (continuous_const.mul hc))))
  have hb (n : Mode) (g : Group3) : ‖H n g‖ ≤ weight A n := by
    simp only [H,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    apply mul_le_of_le_one_right (weight_nonneg _ _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (bounded (height_bound g) _)).trans
      (abs_sinc_le_one _)
  have hs : Summable (fun n => ∫ g, ‖H n g‖ ∂law) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      ?_ (weight_sum hA hd).summable
    intro n
    simpa using integral_mono (hi n).norm (integrable_const _) (hb n)
  have he := (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq
  have hh (g : Group3) : (∑' n, H n g) =
      P (height g) l * total p A (r • axis) (s • north g) := by
    rw [total,radial,← tsum_mul_left]
    exact tsum_congr fun n => mul_left_comm _ _ _
  have hh' (n : Mode) : (∫ g, H n g ∂law) =
      weight A n * (j l (r*radius p n) * j l (s*radius p n)) := by
    unfold H d
    rw [integral_const_mul,single_mode]
  simp_rw [hh,hh'] at he
  rw [angular,← he,← tsum_mul_left,fullEnergy]
  apply tsum_congr
  intro n
  unfold kernel
  ring

theorem summable_energy (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l : ℕ) :
    Summable (fun n => weight A n * kernel (r*radius p n) (s*radius p n) l) := by
  refine Summable.of_norm_bounded ((weight_sum hA hd).summable.mul_right (2*l+1:ℝ)) ?_
  intro n
  simp only [kernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _),
    abs_of_nonneg (show (0:ℝ) ≤ 2*l+1 by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by positivity) (j_abs _ _)).trans
      (mul_le_of_le_one_right (by positivity) (j_abs _ _))) (weight_nonneg _ _)

end Track175.Occupation
