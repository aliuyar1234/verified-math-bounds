module

public import FEI.Mode

/-! A supporting line for the single-coordinate loss as a function
of the squared ratio. The derivative ratio extends across one. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

private def slopeNum (a x : ℝ) :=
  (1+a) * G' (x+1) + (1-a) * G' (x-1) - 2*G' (x+a)

private def slopeDer (a x : ℝ) :=
  (1+a) * G'' (x+1) + (1-a) * G'' (x-1) - 2*G'' (x+a)

private def modeNum (a x : ℝ) :=
  (1+a) * G (x+1) + (1-a) * G (x-1) - 2*G (x+a)

private theorem modeNum_deriv (a x : ℝ) :
    HasDerivAt (modeNum a) (slopeNum a x) x := by
  have dt := hasDerivAt_id' x
  have hp := (G_deriv_all (x+1)).comp x (dt.add_const 1)
  have hn := (G_deriv_all (x-1)).comp x (dt.sub_const 1)
  have hm := (G_deriv_all (x+a)).comp x (dt.add_const a)
  convert (((hp.const_mul (1+a)).add (hn.const_mul (1-a))).sub (hm.const_mul 2)) using 1
  · rfl
  simp [slopeNum]

private theorem slopeNum_deriv {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (h : x ≠ 1) :
    HasDerivAt (slopeNum a) (slopeDer a x) x := by
  have dt := hasDerivAt_id' x
  have hp := (G'_deriv (by linarith : x+1 ≠ 0)).comp x (dt.add_const 1)
  have hn := (G'_deriv (sub_ne_zero.mpr h)).comp x (dt.sub_const 1)
  have hm := (G'_deriv (by linarith : x+a ≠ 0)).comp x (dt.add_const a)
  convert (((hp.const_mul (1+a)).add (hn.const_mul (1-a))).sub (hm.const_mul 2)) using 1
  · rfl
  simp [slopeDer]

private theorem slopeNum_le {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : 0 < x) (h : x ≠ 1) :
    slopeDer a x * x ≤ slopeNum a x := by
  have h₁ := log_le_log (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    (show (x-1)^2 ≤ (x+1)^2 by nlinarith)
  have h₂ := log_le_log (show 0 < (x+a)^2 by positivity)
    (pow_le_pow_left₀ (show 0 ≤ x+a by positivity) (show x+a ≤ x+1 by linarith) 2)
  unfold slopeDer slopeNum G'' G'
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha'.le),
    mul_le_mul_of_nonneg_left h₂ ha]

private theorem grad_tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    G' z + G'' z * (x-z) ≤ G' x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,G',G'',G']
    linarith
  have h₁ := log_le_sub_one_of_pos (div_pos hz h)
  rw [log_div hz.ne' h.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hx
  rw [mul_sub x (z/x),mul_div_cancel₀ _ h.ne'] at h₂
  unfold G' G''
  simp only [log_pow]
  push_cast
  linarith only [h₂]

private theorem slopeNum_nn {a y : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hy : 1 ≤ y) :
    0 ≤ slopeNum a y := by
  have hz : 0 < y+a := by linarith
  have hp := grad_tangent (show 0 ≤ y+1 by linarith) hz
  have hn := grad_tangent (sub_nonneg.mpr hy) hz
  unfold slopeNum
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+a by positivity),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ha'.le)]

private theorem slope_ratio {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    AntitoneOn (fun x => slopeNum a x / x) (Ioi 0) := by
  have step (l r : ℝ) (hl : 0 < l) (hr : l ≤ r) (h : r ≤ 1 ∨ 1 ≤ l) :
      slopeNum a r / r ≤ slopeNum a l / l := by
    have hc : Continuous (slopeNum a) := by
      have := continuous_G'
      unfold slopeNum
      fun_prop
    have hd {x : ℝ} (hx : x ∈ Ioo l r) :
        HasDerivAt (fun z => slopeNum a z / z)
          ((slopeDer a x * x - slopeNum a x * 1)/x^2) x := by
      have hx' := hl.trans hx.1
      have hx'' : x ≠ 1 := by rcases h with h|h <;> linarith [hx.1,hx.2]
      exact (slopeNum_deriv ha hx' hx'').div (hasDerivAt_id' x) hx'.ne'
    have hm : AntitoneOn (fun x => slopeNum a x / x) (Icc l r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hc.continuousOn.div continuousOn_id (fun _ hx => (hl.trans_le hx.1).ne'))
      · rw [interior_Icc]
        exact fun _ hx => (hd hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        change deriv (fun z => slopeNum a z / z) x ≤ 0
        rw [(hd hx).deriv,mul_one]
        have hx'' : x ≠ 1 := by rcases h with h|h <;> linarith [hx.1,hx.2]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (slopeNum_le ha ha' (hl.trans hx.1) hx'')) (sq_nonneg _)
    exact hm ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr
  intro l hl r _ h
  rcases le_total r 1 with hr|hr
  · exact step l r hl h (.inl hr)
  rcases le_total 1 l with hl'|hl'
  · exact step l r hl h (.inr hl')
  exact (step 1 r zero_lt_one hr (.inr le_rfl)).trans (step l 1 hl hl' (.inl le_rfl))

theorem mode_tangent {a y : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hy : 1 ≤ y) :
    ∃ c d : ℝ, 0 ≤ d ∧ c + d*y^2 = mode a y ∧
      ∀ r : ℝ, 0 ≤ r → mode a r ≤ c+d*r^2 := by
  have hy' : 0 < y := by linarith
  have hv : 0 < 2*(1-a^2) := by nlinarith
  let d := slopeNum a y / y / 2
  let H (x : ℝ) := modeNum a x - d*x^2
  have hd (x : ℝ) : HasDerivAt H (slopeNum a x - d*(2*x)) x := by
    convert ((modeNum_deriv a x).sub (((hasDerivAt_id' x).pow 2).const_mul d)) using 1
    norm_num
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht (r : ℝ) (hr : 0 ≤ r) : H r ≤ H y := by
    rcases le_total r y with h|h
    · have h₁ : MonotoneOn H (Icc r y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
        rw [interior_Icc]
        intro x hx
        have hx' := hr.trans_lt hx.1
        have hh := (le_div_iff₀ hx').mp (slope_ratio ha ha' hx' hy' hx.2.le)
        rw [(hd x).deriv]
        unfold d
        linarith only [hh]
      exact h₁ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have h₂ : AntitoneOn H (Icc y r) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
        · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
        rw [interior_Icc]
        intro x hx
        have hx' := hy'.trans hx.1
        have hh := (div_le_iff₀ hx').mp (slope_ratio ha ha' hy' hx' hx.1.le)
        rw [(hd x).deriv]
        unfold d
        linarith only [hh]
      exact h₂ ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  refine ⟨H y / (2*(1-a^2)), d / (2*(1-a^2)),
    div_nonneg (div_nonneg (div_nonneg (slopeNum_nn ha ha' hy) hy'.le)
      (by norm_num)) hv.le, ?_, ?_⟩
  · change (modeNum a y - d*y^2)/_ + _ = modeNum a y / (2*(1-a^2))
    ring
  intro r hr
  have h := div_le_div_of_nonneg_right (ht r hr) hv.le
  change (modeNum a r - d*r^2) / _ ≤ _ at h
  change modeNum a r / (2*(1-a^2)) ≤ _
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end FEI
