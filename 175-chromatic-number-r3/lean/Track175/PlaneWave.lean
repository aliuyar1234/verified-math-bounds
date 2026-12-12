module

public import Track175.Ball
public import Track175.Fourier
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section
namespace Track175

open Set Real Filter Topology MeasureTheory Metric UnitAddTorus
open scoped RealInnerProductSpace

def waveVector (p : ℝ) (n : Mode) : Space :=
  WithLp.toLp 2 fun i => 2 * π * (n i : ℝ) / p

@[simp] theorem waveVector_zero (p : ℝ) : waveVector p 0 = 0 := by
  ext i
  simp [waveVector]

theorem character_exp (p : ℝ) (n : Mode) (v : Space) :
    mFourier n (wrap p v) = Complex.exp (↑⟪waveVector p n, v⟫ * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, wrap, fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [waveVector, div_eq_mul_inv]
  ring

def correlation (p : ℝ) (A : Set Torus) (v : Space) : ℝ :=
  ∑' n, weight A n * cos ⟪waveVector p n, v⟫

theorem correlation_zero {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hg : HasGap p A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Space, |‖v‖ - 1| < ε → correlation p A v = 0 := by
  obtain ⟨ε, hε, h⟩ := gap_spectral_zero hA hg
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hh := Complex.hasSum_re (h v hv)
  simp only [character_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.zero_re] at hh
  exact hh.tsum_eq

theorem correlation_ball {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (p r : ℝ) :
    HasSum (fun n => weight A n * ballWave (waveVector p n) r)
      (∫ x in ball (0 : Space) r, correlation p A x) := by
  let μ := volume.restrict (ball (0 : Space) r)
  let F : Mode → Space → ℝ := fun n x => weight A n * cos ⟪waveVector p n, x⟫
  have hi (n : Mode) : Integrable (F n) μ :=
    (wave_integrable (waveVector p n) r).const_mul _
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      ?_ ((weight_sum hA hd).summable.mul_right (volume.real (ball (0 : Space) r)))
    intro n
    have hc : Integrable (fun _ : Space => weight A n) μ :=
      integrableOn_const (measure_ball_lt_top.ne)
    calc
      _ ≤ ∫ _x, weight A n ∂μ := by
        apply integral_mono (hi n).norm hc
        intro x
        simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg A n)]
        exact mul_le_of_le_one_right (weight_nonneg A n) (abs_cos_le_one _)
      _ = _ := by
        change (∫ _x in ball (0 : Space) r, weight A n) = _
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine (hasSum_integral_of_summable_integral_norm hi hs).congr_fun fun n => ?_
  exact (integral_const_mul _ _).symm

theorem correlation_locally_constant {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hg : HasGap p A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - 1| < ε →
      (∫ x in ball (0 : Space) r, correlation p A x) =
        ∫ x in ball (0 : Space) 1, correlation p A x := by
  obtain ⟨ε, hε, h⟩ := correlation_zero hA hg
  refine ⟨ε, hε, fun r hr => ?_⟩
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [indicator, mem_ball, dist_zero_right]
  obtain ⟨hl, hu⟩ := abs_lt.mp hr
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact h x (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · exact (h x (abs_lt.mpr ⟨by linarith, by linarith⟩)).symm
  · rfl

end Track175
