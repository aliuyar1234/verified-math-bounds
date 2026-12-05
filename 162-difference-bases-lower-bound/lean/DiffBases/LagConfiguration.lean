import DiffBases.RemoteCharge
import DiffBases.PhysicalArc

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- All lag comparisons needed below refer to the same measure of residual
lags. On the doubled circle the restricted support excludes the pole. -/
structure LagConfiguration (f : ℝ → ℝ) (m L : ℝ) (n : ℕ) : Prop where
  period_pos : 1398/1000 ≤ L
  baseline : 2 ≤ (n:ℝ)*L
  frequency : ∃ k : ℤ, trialFrequency*L=k*(2*π)
  loss : ∀ t : ℝ, 0 < t → t ≤ 199/1000 → ∀ z, excess f m z ≠ 0 →
    (1-cos (trialFrequency*t))*(1-circleWindow L t 0 z) ≤ 1-cos (trialFrequency*z)
  lower : ∀ s z : ℝ, 0 ≤ s → s ≤ ‖(z:AddCircle L)‖ → excess f m z ≠ 0 →
    (n=2 ∨ s ≤ 397/1000 ∨ ‖(z:AddCircle L)‖ ≤ 398/1000) →
    1-cos (trialFrequency*s) ≤ 1-cos (trialFrequency*z)

private theorem active_lag {f : ℝ → ℝ} {d m z : ℝ} (hd : 1 ≤ d)
    (support : Function.support f ⊆ Icc (0:ℝ) d) (hne : excess f m z ≠ 0) : |z| ≤ d := by
  by_contra! h
  have H (x : ℝ) : f x*f (x+z)=0 := by
    by_cases hz : f x=0
    · simp [hz]
    have hx := support hz
    by_contra! hp
    have hy := support (right_ne_zero_of_mul hp)
    exact (not_le_of_gt h) (abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩)
  have ho : z ∉ Icc (-1:ℝ) 1 := fun hz ↦ (not_le_of_gt h) ((abs_le.mpr hz).trans hd)
  exact hne (by simp [excess,correlation,H,ho])

private theorem base_period : trialFrequency*shortPeriod=2*π := by
  unfold shortPeriod; field_simp [trialFrequency_pos.ne']

private theorem width : 1398/1000 ≤ shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
private theorem freq_small {t : ℝ} (ht : t ≤ 199/1000) : trialFrequency*t ≤ π := by unfold trialFrequency; linarith [pi_gt_d20]

theorem line_lag_configuration (f : ℝ → ℝ) (m : ℝ) : LagConfiguration f m shortPeriod 2 := by
  refine ⟨width,by norm_num; linarith [width],⟨1,by simpa using base_period⟩,?_,?_⟩
  · intro t ht hs z _
    exact short_circle_loss trialFrequency_pos (by linarith [width]) base_period ht (freq_small hs) z
  · intro s z hs hz _ _
    exact short_folded_cost hs hz

theorem diameter_lag_configuration {f : ℝ → ℝ} (support : Function.support f ⊆ Icc (0:ℝ) (1001/1000))
    (m : ℝ) : LagConfiguration f m (2*shortPeriod) 1 := by
  refine ⟨by linarith [width],by norm_num; linarith [width],⟨2,by push_cast; linear_combination 2*base_period⟩,?_,?_⟩
  · intro t ht hs z hn
    have hz := active_lag (by norm_num) support hn
    have H := short_circle_loss trialFrequency_pos (by linarith [width]) base_period ht (freq_small hs) z
    rw [baseline_window_unfold ht (by linarith [width]) hz] at H
    rw [baseline_window_unfold ht (by linarith [width]) hz]
    exact H
  · intro s z hs hz hn hside
    have ha := active_lag (by norm_num) support hn
    have hh := (AddCircle.norm_coe_eq_abs_iff (p:=2*shortPeriod) (x:=z) (by linarith [width])).mpr
      (by rw [abs_of_pos (by linarith [width] : 0 < 2*shortPeriod)]; linarith [width])
    apply doubled_folded_cost hs ha hz
    rcases hside with h | h | h
    · contradiction
    · exact Or.inr (by linarith [width])
    · rw [hh] at h; exact Or.inl (by linarith [width])

theorem LagConfiguration.integer_cost {f : ℝ → ℝ} {m L : ℝ} {n : ℕ} (conf : LagConfiguration f m L n)
    {i : Inputs} (angle : decode i.angle=trialFrequency) {l : ℤ} (hl : 0 ≤ l)
    (hs : decode l ≤ 398/1000) (z : ℝ) (hz : decode l ≤ ‖(z:AddCircle L)‖)
    (hn : excess f m z ≠ 0) (side : n=2 ∨ decode l ≤ 397/1000 ∨ ‖(z:AddCircle L)‖ ≤ 398/1000) :
    decode (dist i l) ≤ 1-cos (trialFrequency*z) := by
  have ha : 0 ≤ i.angle := (decoded_nonneg_iff _).mp (by rw [angle]; exact trialFrequency_pos.le)
  have H := dist_sound i hl ha (by rw [angle]; unfold trialFrequency; linarith [pi_gt_d20])
  rw [angle] at H
  exact H.trans (conf.lower _ _ ((decoded_nonneg_iff _).mpr hl) hz hn side)

end DiffBases.Certificate
