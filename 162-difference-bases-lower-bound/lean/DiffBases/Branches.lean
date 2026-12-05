import DiffBases.TrialFrequency

namespace DiffBases

open MeasureTheory Set Real

theorem angle_branch {z δ D : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hbudget : z^2+δ ≤ D) :
    ∃ j : Fin 50, z ≤ (j+1:ℝ)/50 * sqrt D ∧ δ ≤ D*(1-((j:ℝ)/50)^2) := by
  let y := 50*z/sqrt D
  have hs := Real.sqrt_pos.mpr hD
  have hs2 := Real.sq_sqrt hD.le
  have hzs : z ≤ sqrt D := Real.le_sqrt_of_sq_le (by linarith)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ 50 := (div_le_iff₀ hs).mpr (by linarith)
  let a := min ⌊y⌋₊ 49
  have hj : a < 50 := by dsimp [a]; omega
  have hlo : (a:ℝ) ≤ y := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hhi : y ≤ (a:ℝ)+1 := by
    dsimp [a]; push_cast
    rw [← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one _).le (by linarith)
  refine ⟨⟨a,hj⟩,?_,?_⟩
  · change z ≤ ((a:ℝ)+1)/50*sqrt D
    linarith [(div_le_iff₀ hs).mp hhi]
  · change δ ≤ D*(1-((a:ℝ)/50)^2)
    have hstart : (a:ℝ)/50*sqrt D ≤ z := by linarith [(le_div_iff₀ hs).mp hlo]
    have hsq := mul_self_le_mul_self (by positivity) hstart
    nlinarith [congrArg (·*((a:ℝ)/50)^2) hs2]

noncomputable def amplitude (f : ℝ → ℝ) (θ : ℝ) :=
  sqrt ((∫ x, f x*cos (θ*x))^2 + (∫ x, f x*sin (θ*x))^2)

theorem density_angle_branch {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m D : ℝ} (hD : 0 < D)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t)
    (hnum : 1-2*m+2*m*(sin trialFrequency/trialFrequency) ≤ D) :
    ∃ j : Fin 50, amplitude f trialFrequency ≤ (j+1:ℝ)/50 * sqrt D ∧
      (∫ t, (1-cos (trialFrequency*t))*excess f m t) ≤ D*(1-((j:ℝ)/50)^2) := by
  have h0 := excess_nonneg hnn hfloor
  refine angle_branch (sqrt_nonneg _) (integral_nonneg_of_ae ?_) hD ?_
  · filter_upwards [h0] with t ht
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one _)) ht
  · unfold amplitude
    rw [Real.sq_sqrt (by positivity),fourier_budget hf hi m trialFrequency_pos]
    exact hnum

end DiffBases
