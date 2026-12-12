module

public import Track175.BallDerivative
public import Track175.PlaneWave

@[expose] public section

/-! The two exact vanishing moments of the normalized, discrete spectrum. -/
noncomputable section
namespace Track175

open Set Real Filter Topology MeasureTheory Metric

def radius (p : ℝ) (n : Mode) : ℝ := ‖waveVector p n‖

@[simp] theorem radius_zero (p : ℝ) : radius p 0 = 0 := by simp [radius]

theorem summable_multiplier {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) {m : Mode → ℝ} (hm : ∀ i, |m i| ≤ 1) :
    Summable (fun n => weight A n * m n) :=
  Summable.of_norm_bounded (weight_sum hA hd).summable fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (hm i)

theorem correlation_ball_deriv {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (p : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    HasDerivAt (fun s => ∫ x in ball (0 : Space) s, correlation p A x)
      ((∑' n, weight A n * sinc (radius p n * r)) * (4 * π * r^2)) r := by
  let f := fun n s => weight A n * ballWave (waveVector p n) s
  let g := fun n s => weight A n * (4 * π * s^2 * sinc (radius p n * s))
  have hg (n : Mode) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 2) : HasDerivAt (f n) (g n s) s :=
    (ballWave_deriv (waveVector p n) hs.1).const_mul _
  have hb (n : Mode) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 2) :
      ‖g n s‖ ≤ weight A n * (16 * π) := by
    have hsq : s^2 ≤ 4 := by nlinarith [hs.1, hs.2]
    simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _),
      abs_of_pos pi_pos, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_pow, sq_abs]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
    have hpos : 0 ≤ 4 * π * s^2 := by positivity
    refine (mul_le_of_le_one_right hpos (abs_sinc_le_one _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hsq pi_pos.le]
  have h := hasDerivAt_tsum_of_isPreconnected
    ((weight_sum hA hd).summable.mul_right (16 * π)) isOpen_Ioo isPreconnected_Ioo
    hg hb (show r ∈ Ioo (0 : ℝ) 2 from ⟨hr,hr'⟩) (correlation_ball hA hd p r).summable
      (show r ∈ Ioo (0 : ℝ) 2 from ⟨hr,hr'⟩)
  have he : (fun s => ∑' n, f n s) =
      fun s => ∫ x in ball (0 : Space) s, correlation p A x :=
    funext fun s => (correlation_ball hA hd p s).tsum_eq
  rw [he] at h
  rw [← tsum_mul_right]
  convert h using 1
  apply tsum_congr
  intro n
  unfold g
  ring

theorem sinc_near_one {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (hg : HasGap p A) :
    ∀ᶠ r : ℝ in 𝓝 1, HasSum (fun n => weight A n * sinc (radius p n * r)) 0 := by
  obtain ⟨ε, hε, h⟩ := correlation_locally_constant hA hg
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num),
    Metric.ball_mem_nhds (1 : ℝ) hε] with r hr hbr
  have hc : HasDerivAt (fun s => ∫ x in ball (0 : Space) s, correlation p A x) 0 r := by
    refine (hasDerivAt_const _ (∫ x in ball (0 : Space) 1, correlation p A x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hbr] with s hs
    exact h s (by simpa only [Metric.mem_ball, Real.dist_eq] using hs)
  have he := (correlation_ball_deriv hA hd p hr.1 hr.2).unique hc
  have hn : 4 * π * r^2 ≠ 0 := by have := hr.1; positivity
  have hz := (mul_eq_zero.mp he).resolve_right hn
  rw [← hz]
  exact (summable_multiplier hA hd fun _ => abs_sinc_le_one _).hasSum

theorem sinc_moment {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (hg : HasGap p A) :
    HasSum (fun n => weight A n * sinc (radius p n)) 0 := by
  simpa only [mul_one] using (sinc_near_one hA hd hg).self_of_nhds

theorem cosine_moment {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (hg : HasGap p A) :
    HasSum (fun n => weight A n * cos (radius p n)) 0 := by
  let f := fun n (s : ℝ) => weight A n * (s * sinc (radius p n * s))
  let g := fun n (s : ℝ) => weight A n * cos (radius p n * s)
  have hf (n : Mode) (s : ℝ) : HasDerivAt (f n) (g n s) s :=
    (radius_sinc_deriv (radius p n) s).const_mul _
  have hb (n : Mode) (s : ℝ) : ‖g n s‖ ≤ weight A n := by
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (abs_cos_le_one _)
  have hs : Summable (fun n => f n 1) := by
    simpa [f] using (sinc_moment hA hd hg).summable
  have h := hasDerivAt_tsum (weight_sum hA hd).summable hf hb hs 1
  have hh : HasDerivAt (fun s => ∑' n, f n s) 0 1 := by
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [sinc_near_one hA hd hg] with r hr
    have he : HasSum (fun n => f n r) (0 * r) := by
      exact (hr.mul_right r).congr_fun fun n => by unfold f; ring
    simpa only [zero_mul] using he.tsum_eq
  have he := h.unique hh
  simp only [g, mul_one] at he
  rw [← he]
  exact (summable_multiplier hA hd fun _ => abs_cos_le_one _).hasSum

end Track175
