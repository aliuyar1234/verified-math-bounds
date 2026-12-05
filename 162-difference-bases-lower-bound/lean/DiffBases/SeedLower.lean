import DiffBases.WindowBalance
import DiffBases.InputSoundness
import DiffBases.DistanceSoundness

open MeasureTheory Real Set

namespace DiffBases

/-- On one half-period the cosine deficit controls the loss of a parabolic window. -/
theorem parabolic_loss_le {w t u : ℝ} (hw : 0 < w) (ht : 0 < t) (hu : 0 ≤ u)
    (htπ : w*t ≤ π) (huπ : w*u ≤ π) :
    (1-cos (w*t))*(1-window t u) ≤ 1-cos (w*u) := by
  by_cases hh : u ≤ t
  · have hl := div_nonneg hu ht.le
    have hh' := (div_le_one ht).mpr hh
    have ha : 0 ≤ w*t/2 := by positivity
    have hb : w*t/2 ≤ π := by linarith [pi_pos]
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨ha,hb⟩
      (sub_nonneg.mpr hh') hl (show 1-u/t+u/t=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
    rw [show (u/t)*(w*t/2) = w*u/2 by field_simp] at hc
    have hrms := pow_le_pow_left₀ (mul_nonneg hl (sin_nonneg_of_nonneg_of_le_pi ha hb)) hc 2
    have cosv (s : ℝ) : 1-cos s = 2*sin (s/2)^2 := by
      conv_lhs => rw [show s=2*(s/2) by ring,cos_two_mul]
      nlinarith [sin_sq_add_cos_sq (s/2)]
    have hi := pow_le_pow_left₀ hu hh 2
    rw [window,max_eq_right (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos ht)).mpr hi)),cosv,cosv]
    field_simp at hrms ⊢
    linarith
  · have hi := pow_le_pow_left₀ ht.le (le_of_not_ge hh) 2
    rw [window,max_eq_left (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos ht)).mpr hi)),sub_zero,mul_one]
    linarith [cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hw.le ht.le) huπ
      (mul_le_mul_of_nonneg_left (le_of_not_ge hh) hw.le)]

theorem short_circle_loss {w L t : ℝ} (hw : 0 < w) (hL : 0 < L) (hp : w*L = 2*π)
    (ht : 0 < t) (htπ : w*t ≤ π) (z : ℝ) :
    (1-cos (w*t))*(1-circleWindow L t 0 z) ≤ 1-cos (w*z) := by
  let v := centeredCoordinate L 0 z
  have hn : ‖(z:AddCircle L)‖ = |v| := by simp [v,centeredCoordinate,AddCircle.norm_eq]
  have hv := centeredCoordinate_abs hL 0 z
  have harg : w*|v| ≤ π := by
    have h := mul_le_mul_of_nonneg_left hv hw.le
    dsimp [v] at *
    linarith
  have hcos : cos (w*|v|) = cos (w*z) := by
    rw [← abs_of_pos hw,← abs_mul,cos_abs,abs_of_pos hw]
    dsimp [v,centeredCoordinate]
    simp only [sub_zero,mul_sub]
    rw [show w*((round (L⁻¹*z):ℝ)*L) = (round (L⁻¹*z):ℝ)*(2*π) by rw [← hp]; ring,
      cos_sub_int_mul_two_pi]
  simpa only [circleWindow,zero_sub,norm_neg,hn,hcos] using parabolic_loss_le hw ht (abs_nonneg v) htπ harg

/-- The probability-average of the potential is bounded by its circular maximum. -/
theorem mean_le_circle_peak (μ : Measure ℝ) [IsProbabilityMeasure μ] {L t : ℝ}
    {c : AddCircle L} (hmax : ∀ b : AddCircle L, (∫ x, circleWindow L t b x ∂μ) ≤
      ∫ x, circleWindow L t c x ∂μ) :
    (∫ p : ℝ×ℝ, circleWindow L t 0 (p.2-p.1) ∂μ.prod μ) ≤ ∫ x, circleWindow L t c x ∂μ := by
  have H : Integrable (fun p : ℝ×ℝ ↦ circleWindow L t 0 (p.2-p.1)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold circleWindow window; fun_prop)
    filter_upwards with p
    rw [circleWindow,window,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  rw [integral_prod_symm _ H]
  have he (x y : ℝ) : circleWindow L t 0 (y-x) = circleWindow L t (y:AddCircle L) x := by
    simp [circleWindow,norm_sub_rev]
  simp_rw [he]
  have h := integral_mono H.integral_prod_right (integrable_const (∫ x, circleWindow L t c x ∂μ)) (fun y ↦ by
    simpa only [he] using hmax (y:AddCircle L))
  simpa only [he,integral_const,probReal_univ,one_smul] using h

/-- Integrating any pointwise bound on the window loss pays for it with
the cosine deficit. The premise may hold only almost everywhere on the excess. -/
theorem mean_window_seed_floor {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m L t w : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hL : 1+t ≤ L) (hpos : 0 < 1-cos (w*t))
    (hloss : ∀ᵐ z ∂volume,
      ((1-cos (w*t))*(1-circleWindow L t 0 z))*excess f m z ≤ (1-cos (w*z))*excess f m z)
    {c : AddCircle L} (hmax : ∀ b : AddCircle L, (∫ x, circleWindow L t b x ∂densityLaw f) ≤
      ∫ x, circleWindow L t c x ∂densityLaw f) :
    1-2*m+4*m*t/3 - (∫ z, (1-cos (w*z))*excess f m z)/(1-cos (w*t)) ≤
      ∫ x, circleWindow L t c x ∂densityLaw f := by
  let W := circleWindow L t 0
  have hcont : Continuous W := by unfold W circleWindow window; fun_prop
  have hE := (excess_mass hint hi m).1
  have hw : Integrable (fun z ↦ (1-W z)*excess f m z) := by
    refine hE.bdd_mul (c:=1) ((continuous_const.sub hcont).aestronglyMeasurable) (Filter.Eventually.of_forall (fun z ↦ ?_))
    change ‖1-max 0 (1-‖0-(z:AddCircle L)‖^2/t^2)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [le_max_left (0:ℝ) (1-‖0-(z:AddCircle L)‖^2/t^2),
      show max 0 (1-‖0-(z:AddCircle L)‖^2/t^2) ≤ 1 from max_le zero_le_one (sub_le_self _ (by positivity))]
  have hd : Integrable (fun z ↦ (1-cos (w*z))*excess f m z) := by
    refine hE.bdd_mul (c:=2) (by fun_prop) (Filter.Eventually.of_forall (fun z ↦ ?_))
    exact (abs_le.mpr ⟨by linarith [cos_le_one (w*z)],by linarith [neg_one_le_cos (w*z)]⟩ : |1-cos (w*z)| ≤ 2)
  have hc := integral_mono_ae (hw.const_mul (1-cos (w*t))) hd (by filter_upwards [hloss] with z hz; simpa only [← mul_assoc,W] using hz)
  rw [integral_const_mul] at hc
  have hz := (le_div_iff₀ hpos).mpr (by linarith : (∫ z, (1-W z)*excess f m z)*(1-cos (w*t)) ≤ _)
  let : IsProbabilityMeasure (densityLaw f) := density_probability hint hnn hi
  have hpeak := mean_le_circle_peak _ hmax
  have hb := mean_window_balance hf hint hnn hi m ht ht1 hL
  dsimp only [W] at hz
  linarith

end DiffBases
