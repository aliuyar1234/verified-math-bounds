module

public import FEI.Envelope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A scalar majorant for the symmetric two-point loss. We compare
second derivatives on an interval avoiding the origin, then take the
continuous endpoint. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set Cube

def G' (x : ℝ) := 2*x*(log (x^2)+1)
def G'' (x : ℝ) := 2*log (x^2)+6

theorem continuous_G : Continuous G :=
  continuous_mul_log.comp (continuous_id.pow 2)

theorem continuous_G' : Continuous G' := by
  have he : G' = fun x => 4*(x*log x) + 2*x := by
    funext x
    rw [G',log_pow]
    push_cast
    ring
  rw [he]
  exact (continuous_const.mul continuous_mul_log).add (continuous_const.mul continuous_id)

theorem G_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt G (G' x) x := by
  have h := (hasDerivAt_id' x).pow 2
  have he := h.mul (h.log (pow_ne_zero _ hx))
  convert he using 1
  · rfl
  unfold G'
  norm_num
  field_simp

theorem G'_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt G' (G'' x) x := by
  have he := ((hasDerivAt_id' x).const_mul 2).mul
    (((((hasDerivAt_id' x).pow 2).log (pow_ne_zero 2 hx))).add_const 1)
  convert he using 1
  · rfl
  unfold G''
  norm_num
  field_simp
  ring

private def rem (u r s : ℝ) :=
  (G (u+s)+G (u-s))/2 - G u - s^2*(2+log r+u^2/r) + s^4/(6*r)

private def rem' (u r s : ℝ) :=
  (G' (u+s)-G' (u-s))/2 - 2*s*(2+log r+u^2/r) + 4*s^3/(6*r)

private theorem rem_slope {s u r : ℝ} (hs : 0 < s) (hu : s < u) :
    HasDerivAt (rem u r) (rem' u r s) s := by
  have hp := (G_deriv (by linarith : u+s ≠ 0)).comp s ((hasDerivAt_id' s).const_add u)
  have hn := (G_deriv (by linarith : u-s ≠ 0)).comp s ((hasDerivAt_id' s).const_sub u)
  have he := (((((hp.add hn).div_const 2).sub_const (G u)).sub
    (((hasDerivAt_id' s).pow 2).mul_const (2+log r+u^2/r))).add
    (((hasDerivAt_id' s).pow 4).div_const (6*r)))
  convert he using 1
  · rfl
  unfold rem'
  norm_num
  ring

private theorem rem_curvature {s u r : ℝ} (hs : 0 < s) (hu : s < u) :
    HasDerivAt (rem' u r) ((G'' (u+s)+G'' (u-s))/2 -
      2*(2+log r+u^2/r) + 2*s^2/r) s := by
  have hp := (G'_deriv (by linarith : u+s ≠ 0)).comp s ((hasDerivAt_id' s).const_add u)
  have hn := (G'_deriv (by linarith : u-s ≠ 0)).comp s ((hasDerivAt_id' s).const_sub u)
  have he := ((((hp.sub hn).div_const 2).sub
    (((hasDerivAt_id' s).const_mul 2).mul_const (2+log r+u^2/r))).add
    ((((hasDerivAt_id' s).pow 3).const_mul 4).div_const (6*r)))
  convert he using 1
  · rfl
  norm_num
  ring

private theorem rem_concave {s u r : ℝ} (hs : 0 < s) (hu : s < u) (hr : 0 < r) :
    deriv (rem' u r) s ≤ 0 := by
  have h₁ : 0 < u+s := by linarith
  have h₂ : 0 < u-s := by linarith
  have H := log_le_sub_one_of_pos (div_pos (mul_pos h₁ h₂) hr)
  rw [log_div (by positivity) hr.ne',log_mul h₁.ne' h₂.ne',
    show (u+s)*(u-s)/r = u^2/r-s^2/r by ring] at H
  rw [(rem_curvature hs hu).deriv,G'',G'',log_pow,log_pow]
  push_cast
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]

theorem symmetric_local {s u r : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) (hr : 0 < r) :
    (G (u+s)+G (u-s))/2 - G u ≤ s^2*(2+log r+u^2/r) - s^4/(6*r) := by
  have hc : Continuous (rem' u r) := by
    have := continuous_G'
    unfold rem'
    fun_prop
  have h₁ : AntitoneOn (rem' u r) (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
    · rw [interior_Icc]
      exact fun _ h => (rem_curvature h.1 h.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun _ h => rem_concave h.1 h.2 hr
  have hd : Continuous (rem u r) := by
    have := continuous_G
    unfold rem
    fun_prop
  have h₂ : AntitoneOn (rem u r) (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuousOn
    · rw [interior_Icc]
      exact fun _ h => (rem_slope h.1 h.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(rem_slope ht.1 ht.2).deriv]
      apply le_trans (h₁ ⟨le_rfl,hs.trans hu⟩ ⟨ht.1.le,ht.2.le⟩ ht.1.le)
      simp [rem']
  have he := h₂ ⟨le_rfl,hs.trans hu⟩ ⟨hs,hu⟩ hs
  unfold rem at he
  norm_num at he
  linarith only [he]


theorem G_neg (u : ℝ) : G (-u) = G u := by simp [G]

private theorem tangent_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x + 1 - x/y ≤ log y := by
  have he := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at he
  linarith

private theorem symmetric_unit_small {u r : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1) (hr : 5/6 ≤ r) :
    (G (u+1)+G (u-1))/2 - G u ≤ 2+log r+(u^2-1/6)/r := by
  have h := symmetric_local hl hu (show (0:ℝ) < 5/6 by norm_num)
  rw [add_comm 1 u, show 1-u = -(u-1) by ring,G_neg,show G 1 = 0 by simp [G]] at h
  have hx : -G u ≤ 1 - u^2 := by
    simpa [G,ent] using ent_le (sq_nonneg u)
  have hy : -1/5 ≤ log (5/6) := by
    have H := tangent_log zero_lt_one (show (0:ℝ) < 5/6 by norm_num)
    rw [log_one] at H
    linarith
  have h₀ : 0 < r := by linarith
  have hn : 0 ≤ 1-u^2 := sub_nonneg.mpr (pow_le_one₀ hl hu)
  have H := tangent_log (show (0:ℝ) < 5/6 by norm_num) h₀
  have hL : (1-u^2)/r ≤ (1-u^2)/(5/6) := div_le_div_of_nonneg_left hn (by norm_num) hr
  have hh : 0 ≤ (1-u^2)*(4/5 + log (5/6) - u^2/5) :=
    mul_nonneg hn (by linarith)
  simp only [div_eq_mul_inv] at h H hL hh ⊢
  linarith only [h,hx,H,hL,hh]

theorem symmetric_unit (u : ℝ) {r : ℝ} (hr : 5/6 ≤ r) :
    (G (u+1)+G (u-1))/2 - G u ≤ 2+log r+(u^2-1/6)/r := by
  have he (x : ℝ) (hx : 0 ≤ x) :
      (G (x+1)+G (x-1))/2 - G x ≤ 2+log r+(x^2-1/6)/r := by
    rcases le_total x 1 with hu|hu
    · exact symmetric_unit_small hx hu hr
    apply (symmetric_local zero_le_one hu (show 0 < r by linarith)).trans
    apply le_of_eq
    ring
  rcases le_total 0 u with h|h
  · exact he _ h
  have H := he (-u) (neg_nonneg.mpr h)
  rw [show -u+1 = -(u-1) by ring, show -u-1 = -(u+1) by ring,G_neg,G_neg,G_neg,neg_sq,add_comm] at H
  exact H

theorem G_product (x y : ℝ) : G (x*y) = y^2*G x + x^2*G y := by
  by_cases hx : x = 0
  · simp [hx,G]
  by_cases hy : y = 0
  · simp [hy,G]
  unfold G
  rw [mul_pow,log_mul (pow_ne_zero _ hx) (pow_ne_zero _ hy)]
  ring

theorem fair_support {r : ℝ} (hr : 5/6 ≤ r) :
    SupportsDrop (fair bit) (2+log r - 1/(6*r)) (1/r) := by
  intro l t
  let u := (t+l)/2
  let s := (t-l)/2
  have he : pairDrop (fair bit) l t = (G (u+s)+G (u-s))/2 - G u - G s := by
    have hp : (fair bit).val = (1/2:ℝ) := rfl
    rw [pairDrop,bitVar,hp, show u+s = t by unfold u s; ring,
      show u-s = l by unfold u s; ring,show (1-1/2)*l + 1/2*t = u by unfold u; ring]
    change _ - _ * G s = _
    ring
  rw [he,show bitVar (fair bit) = 1 by norm_num [bitVar,fair],one_mul]
  change _ ≤ (2+log r-1/(6*r))*s^2+(1/r)*u^2
  have hr' : 0 < r := by linarith
  by_cases hs : s = 0
  · simp [hs, G]
    positivity
  have H := mul_le_mul_of_nonneg_right (symmetric_unit (u/s) hr) (sq_nonneg s)
  have h₁ := G_product (u/s+1) s
  have h₂ := G_product (u/s-1) s
  have h₃ := G_product (u/s) s
  rw [add_mul,div_mul_cancel₀ _ hs,one_mul] at h₁
  rw [sub_mul,div_mul_cancel₀ _ hs,one_mul] at h₂
  rw [div_mul_cancel₀ _ hs] at h₃
  rw [h₁,h₂,h₃]
  apply le_trans _ (le_of_eq (show (2+log r+((u/s)^2-1/6)/r)*s^2 =
    (2+log r-1/(6*r))*s^2+(1/r)*u^2 by field_simp; ring))
  apply le_trans _ H
  apply le_of_eq
  ring

end FEI
