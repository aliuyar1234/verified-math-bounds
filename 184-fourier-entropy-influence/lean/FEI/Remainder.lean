module

public import FEI.Curvature

/-! Quadratic and linear bounds for the Taylor remainder along a coefficient
pair. The first derivative is continuous when a coefficient crosses zero. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set Filter Topology

theorem G_deriv_all (x : ℝ) : HasDerivAt G (G' x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have he : slope G 0 = fun t => 2 * (t * log t) := by
      funext t
      rw [slope_def_field]
      by_cases ht : t = 0
      · simp [ht,G]
      simp only [G,log_pow]
      push_cast
      field_simp
      ring
    rw [he]
    have hh : ContinuousWithinAt (fun t : ℝ => 2 * (t * log t)) {0}ᶜ 0 :=
      (continuous_const.mul continuous_mul_log).continuousWithinAt
    simpa [G',ContinuousWithinAt] using hh
  exact G_deriv hx

private theorem slope_bound {x z : ℝ} (hz : z ≠ 0) {g : ℝ → ℝ} (hc : Continuous g)
    (hd : ∀ t : ℝ, 0 < t → x+t*z ≠ 0 → ∃ d : ℝ, HasDerivAt g d t ∧ d ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ g 0 := by
  have step (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b)
      (hs : ∀ s : ℝ, a < s → s < b → x+s*z ≠ 0) : g b ≤ g a := by
    have H : AntitoneOn g (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      · rw [interior_Icc]
        intro s h
        obtain ⟨d,h',_⟩ := hd s (ha.trans_lt h.1) (hs s h.1 h.2)
        exact h'.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s h
        obtain ⟨d,h',hn⟩ := hd s (ha.trans_lt h.1) (hs s h.1 h.2)
        exact h'.deriv.trans_le hn
    exact H ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  by_cases h : ∃ s : ℝ, 0 < s ∧ s < t ∧ x+s*z = 0
  · obtain ⟨s,hs,hh,he⟩ := h
    have uniq {u : ℝ} (hu : x+u*z = 0) : u = s :=
      mul_right_cancel₀ hz (by linarith)
    exact (step s t hs.le hh.le fun u h₁ _ hh' => h₁.ne (uniq hh').symm).trans
      (step 0 s le_rfl hs.le fun u _ h₂ hh' => h₂.ne (uniq hh'))
  exact step 0 t le_rfl ht fun s h₁ h₂ he => h ⟨s,h₁,h₂,he⟩


private theorem remainder_bound (x z A B C : ℝ)
    (h : ∀ t : ℝ, 0 < t → x+t*z ≠ 0 → G'' (x+t*z) ≤ 2*A+6*B*t+12*C*t^2) :
    G (x+z) - G x - z * G' x ≤ z^2 * (A+B+C) := by
  by_cases hz : z = 0
  · simp [hz]
  let F (t : ℝ) := G (x+t*z) - t*(z*G' x) - z^2*(A*t^2+B*t^3+C*t^4)
  let F' (t : ℝ) := G' (x+t*z)*z - z*G' x - z^2*(2*A*t+3*B*t^2+4*C*t^3)
  have hc : Continuous F' := by
    have := continuous_G'
    unfold F'
    fun_prop
  have hd (t : ℝ) (ht : 0 < t) (hn : x+t*z ≠ 0) :
      ∃ d : ℝ, HasDerivAt F' d t ∧ d ≤ 0 := by
    have dt := hasDerivAt_id' t
    have hg := (G'_deriv hn).comp t ((dt.mul_const z).const_add x)
    refine ⟨z^2*(G'' (x+t*z) - (2*A+6*B*t+12*C*t^2)), ?_,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (h t ht hn))⟩
    have H := (((hg.mul_const z).sub_const (z*G' x)).sub
      ((((dt.const_mul (2*A)).add ((dt.pow 2).const_mul (3*B))).add
        ((dt.pow 3).const_mul (4*C))).const_mul (z^2)))
    convert H using 1
    · rfl
    norm_num
    ring
  have hd' (t : ℝ) : HasDerivAt F (F' t) t := by
    have dt := hasDerivAt_id' t
    have hg := (G_deriv_all (x+t*z)).comp t ((dt.mul_const z).const_add x)
    have H := ((hg.sub (dt.mul_const (z*G' x))).sub
      (((((dt.pow 2).const_mul A).add ((dt.pow 3).const_mul B)).add
        ((dt.pow 4).const_mul C)).const_mul (z^2)))
    convert H using 1
    · rfl
    unfold F'
    norm_num [hz]
    ring
  have hF : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt).continuousOn
    · exact fun t _ => (hd' t).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd' t).deriv]
      apply (slope_bound hz hc hd ht.1.le).trans
      simp [F',mul_comm]
  have he := hF ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  simp [F] at he
  linarith only [he]

theorem rem_square (x z : ℝ) {r : ℝ} (hr : 0 < r) :
    G (x+z) - G x - z * G' x ≤ z^2 * (2 + log r + (x^2 + 2*x*z/3 + z^2/6)/r) := by
  apply (remainder_bound x z (2+log r+x^2/r) (2*x*z/3/r) (z^2/6/r) ?_).trans_eq
  · ring
  intro t _ hn
  have h := log_le_sub_one_of_pos (div_pos (sq_pos_of_ne_zero hn) hr)
  rw [log_div (pow_ne_zero _ hn) hr.ne'] at h
  unfold G''
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem rem_abs (x z : ℝ) {r : ℝ} (hr : 0 < r) :
    G (x+z) - G x - z * G' x ≤ z^2 * (1 + 2*log r + 2*(|x|+|z|/3)/r) := by
  apply (remainder_bound x z (1+2*log r+2*|x|/r) (2*|z|/3/r) 0 ?_).trans_eq
  · ring
  intro t ht hn
  have h := log_le_sub_one_of_pos (div_pos (abs_pos.mpr hn) hr)
  rw [log_div (abs_ne_zero.mpr hn) hr.ne',log_abs] at h
  have hj := div_le_div_of_nonneg_right (abs_add_le x (t*z)) hr.le
  rw [abs_mul,abs_of_pos ht] at hj
  rw [G'',log_pow]
  push_cast
  simp only [div_eq_mul_inv] at h hj ⊢
  linarith only [h,hj]

end FEI
