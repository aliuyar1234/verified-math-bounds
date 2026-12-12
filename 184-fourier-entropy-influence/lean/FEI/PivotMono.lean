module

public import FEI.ModeUpper
public import FEI.Boundary

/-! A reduction of the moving pivotal estimate to the upper endpoint of the
ratio interval. The short interval is controlled directly by the chord
of the exponential. On the long interval the logarithmic terms grow by
at least the possible decrease of the leading correction. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

private theorem log_bridge {y : ℝ} (hy : 1 < y) : log y ≤ (y^2-1)/(2*y) := by
  have hp : 0 < y := by linarith
  let z := (y-1)/(y+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hu : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : (1+z)/(1-z) = y := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    unfold z
    field_simp
    ring
  have hs : 1-z^2 = 4*y/(y+1)^2 := by
    unfold z
    field_simp
    ring
  have H := log_div_le_sum_range_add hz hu 0
  rw [he,hs] at H
  norm_num at H
  have h : z/(4*y/(y+1)^2) = (y^2-1)/(4*y) := by
    unfold z
    field_simp
    ring
  rw [h] at H
  field_simp at H ⊢
  linarith only [H]

theorem modeUpper_mono {y a b : ℝ} (hy : 1 ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    modeUpper a y ≤ modeUpper b y := by
  have hp : 0 < y := by linarith
  have h₁ : 2*a/(3*y) - (1+a^2)/(6*y^2) ≤ 2*b/(3*y) - (1+b^2)/(6*y^2) := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 4*y-a-b by linarith)]
  have h₂ := div_le_div_of_nonneg_right (add_le_add hab (pow_le_pow_left₀ ha hab 3))
    (show 0 ≤ 15*y^3 by positivity)
  unfold modeUpper
  linarith only [h₁,h₂]

private theorem short_curve {y a : ℝ} (hy : 1 < y) (hu : y ≤ 8/5)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    4*log y/(y^2-1)+modeUpper a y ≤ 5.17 + 11/15*a := by
  have hp : 0 < y := by linarith
  have hq : 0 < y^2 - 1 := by nlinarith
  have H : 4*log y/(y^2-1) + 2*log y ≤ 89/40 := by
    calc
      _ ≤ 4*((y^2-1)/(2*y))/(y^2-1) + 2*((y^2-1)/(2*y)) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_bridge hy)
          (by norm_num)) hq.le) (mul_le_mul_of_nonneg_left (log_bridge hy) (by norm_num))
      _ = y + 1/y := by field_simp; ring
      _ ≤ _ := by field_simp; nlinarith
  have h₁ : 2*a/(3*y) ≤ 2*a/3 := by field_simp; nlinarith
  have h₂ : (a+a^3)/(15*y^3) ≤ a/15 + a^2/(6*y^2) := by
    field_simp
    linarith only [mul_nonneg ha (sub_nonneg.mpr (one_le_pow₀ hy.le (n := 3))),
      mul_nonneg (sq_nonneg a) (show 0 ≤ 5*y-2*a by linarith)]
  have h₃ : 0.06 + a^2/(6*y^2) ≤ (1+a^2)/(6*y^2) := by
    field_simp
    nlinarith
  unfold modeUpper
  linarith only [H,h₁,h₂,h₃]

private theorem long_poly {y u : ℝ} (hy : 8/5 ≤ y) (hu : y ≤ u) :
    0 ≤ 3*u*(2*y*(u^2+1)-(u+y)^2) - (u+y)*(u^2-1) := by
  let v := y-8/5
  let d := u-y
  have hv : 0 ≤ v := sub_nonneg.mpr hy
  have hd : 0 ≤ d := sub_nonneg.mpr hu
  have he : 3*u*(2*y*(u^2+1)-(u+y)^2) - (u+y)*(u^2-1) =
      336/625 + 1498/125*v + 774/25*v^2 + 122/5*v^3 + 6*v^4 +
      d*(1261/125 + 1286/25*v + 287/5*v^2 + 18*v^3) +
      d^2*(392/25 + 193/5*v + 18*v^2) + d^3*(28/5 + 6*v) := by
    unfold v d
    ring
  rw [he]
  positivity

private theorem long_log {y u : ℝ} (hy : 8/5 ≤ y) (hu : y ≤ u) :
    4*log y/(y^2-1) + 2*log y + 2*(u-y)/(3*y*u) ≤ 4*log u/(u^2-1) + 2*log u := by
  have hp : 0 < y := by linarith
  have hu' := hp.trans_le hu
  have hq : 0 < y^2 - 1 := by nlinarith
  have hr : 0 < u^2 - 1 := by nlinarith
  have hd : 0 ≤ u-y := sub_nonneg.mpr hu
  have hl := log_diff_lower hp hu
  have hm := log_bridge (show 1 < y by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(u^2+1)/(u^2-1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 4*(u-y)*(u+y)/((u^2-1)*(y^2-1)) by positivity)
  have h₃ : 2*(u-y)/(3*y*u) ≤ 2*(u^2+1)/(u^2-1)*(2*(u-y)/(u+y)) -
      4*(u-y)*(u+y)/((u^2-1)*(y^2-1))*((y^2-1)/(2*y)) := by
    field_simp
    linarith only [mul_nonneg hd (long_poly hy hu)]
  have he : 4*log u/(u^2-1)+2*log u-(4*log y/(y^2-1)+2*log y) =
      2*(u^2+1)/(u^2-1)*(log u-log y) -
      4*(u-y)*(u+y)/((u^2-1)*(y^2-1))*log y := by
    field_simp
    ring
  linarith only [h₁,h₂,h₃,he]

private theorem long_curve {y u a : ℝ} (hy : 8/5 ≤ y) (hu : y ≤ u) (ha : a ≤ 1) :
    4*log y/(y^2-1)+modeUpper a y ≤ 4*log u/(u^2-1)+modeUpper a u := by
  have hp : 0 < y := by linarith
  have hu' := hp.trans_le hu
  have hd : 0 ≤ u-y := sub_nonneg.mpr hu
  have h₁ : 2*a/(3*y) - 2*a/(3*u) ≤ 2*(u-y)/(3*y*u) := by
    field_simp
    linarith only [mul_nonneg hd (sub_nonneg.mpr ha)]
  have h₂ : 0 ≤ 5*u*y*(u+y) - 2*a*(u^2+u*y+y^2) := by
    linarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 5*y-3 by linarith),
      mul_nonneg (sq_nonneg y) (show 0 ≤ 5*u-3 by linarith),
      mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ u^2+u*y+y^2 by positivity),
      sq_nonneg (u-y)]
  have h₃ : (a+a^3)/(15*y^3) - (1+a^2)/(6*y^2) ≤
      (a+a^3)/(15*u^3) - (1+a^2)/(6*u^2) := by
    field_simp
    linarith only [mul_nonneg hd h₂]
  unfold modeUpper
  linarith only [long_log hy hu,h₁,h₃]

theorem pivot_mono {y u a t k : ℝ} (ht : t ∈ interiorTime) (hy : 1 < y)
    (hyu : y ≤ u) (ha : 0 ≤ a) (hat : a ≤ exp t - 1) (_hu : 46/25 ≤ u)
    (hk : (15/2 + 11*timeFrac t/10)*log 2 ≤ k)
    (he : 4*log u/(u^2-1)+modeUpper (exp t - 1) u ≤ k) :
    4*log y/(y^2-1)+modeUpper a y ≤ k := by
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (log 2))
    (sub_nonneg.mpr hu) hl (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,exp_log (by norm_num : (0:ℝ)<2),
    show timeFrac t * log 2 = t from div_mul_cancel₀ _ log2pos.ne'] at h
  have hb : exp t - 1 ≤ timeFrac t := by linarith
  rcases le_total y (8/5) with hs|hs
  · apply (short_curve hy hs ha (hat.trans (hb.trans hu))).trans
    have hln : (0.69:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    linarith only [ha,hat,hb,hk,hln,mul_le_mul_of_nonneg_left hln hl]
  apply le_trans _ he
  apply le_trans _ (long_curve hs hyu (hb.trans hu))
  exact add_le_add le_rfl (modeUpper_mono hy.le ha hat (hb.trans hu))

end FEI
