module

public import FEI.ModeUpper
public import FEI.PivotCurvePoly

/-! The two endpoint bounds in (F4). A rational approximation to the
logarithm has a nonnegative derivative error on the whole positive ray.
The remaining inequalities use exact polynomials on the unit interval. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

namespace Curve

private def err (y : ℝ) := log y - 3*(y^2-9)/(y^2+12*y+9)

private theorem err_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt err ((y-3)^4/(y*(y^2+12*y+9)^2)) y := by
  have hd := hasDerivAt_id' y
  have h₀ : 0 < y^2+12*y+9 := by positivity
  have h := (hasDerivAt_log hy.ne').sub
    (((((hd.pow 2).sub_const 9).const_mul 3)).div
      ((((hd.pow 2).add (hd.const_mul 12)).add_const 9)) h₀.ne')
  convert h using 1
  · rfl
  norm_num
  field_simp
  ring

private theorem log_bound {y : ℝ} (hy : 0 < y) (hu : y ≤ 9/2) :
    log y ≤ 1.0988 + 3*(y^2-9)/(y^2+12*y+9) := by
  have hm : MonotoneOn err (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun _ h => (err_deriv h).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun _ h => (err_deriv h).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      change 0 < x at hx
      rw [(err_deriv hx).deriv]
      positivity
  have H := log_div_le_sum_range_add (show (0:ℝ) ≤ 1/17 by norm_num) (by norm_num) 2
  rw [show ((1:ℝ)+1/17)/(1-1/17) = 9/8 by norm_num] at H
  norm_num [Finset.sum_range_succ] at H
  have hp : log (9/2) = log (9/8) + 2 * log 2 := by
    rw [← log_four,← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := hm hy (show (0:ℝ) < 9/2 by norm_num) hu
  unfold err at h
  linarith only [h,hp,H,log_two_lt_d9]

private theorem exp_bound {t : ℝ} (ht : t ∈ interiorTime) :
    exp t - 1 ≤ expHi (timeFrac t) := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hs : t ≤ 0.69315*x := by
    have hh : x*log 2 = t := div_mul_cancel₀ _ log2pos.ne'
    linarith only [hh,mul_le_mul_of_nonneg_right (show log 2 ≤ 0.69315 by
      linarith [log_two_lt_d9]) hl]
  have h := Real.exp_bound' (show 0 ≤ 0.69315*x by positivity)
    (show 0.69315*x ≤ 1 by linarith) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  change _ ≤ expHi x
  unfold expHi
  have hx : x^4 ≤ x^3 := pow_le_pow_of_le_one hl hu (by norm_num)
  linarith only [exp_le_exp.mpr hs,h,hx,show 0 ≤ x^3 by positivity,sq_nonneg x]

private theorem rem_mono {a b y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hy : 1 < y) : remNum a y ≤ remNum b y := by
  have hc : 0 ≤ 20*y^2-5*(a+b)*y + 2*(1+a^2+a*b+b^2) := by
    have h₀ : a+b ≤ 4 := by linarith
    have h₁ : 0 ≤ b := ha.trans hab
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ y by linarith),
      mul_nonneg ha h₁,sq_nonneg a,sq_nonneg b,
      mul_nonneg (sub_nonneg.mpr hy.le) (show 0 ≤ y by linarith)]
  unfold remNum
  linarith only [mul_nonneg (sub_nonneg.mpr hab) hc]

set_option maxHeartbeats 1500000 in
theorem endpoint {t y k : ℝ} (ht : t ∈ interiorTime) (hy : 1 < y) (hu : y ≤ 9/2)
    (hs : 0 ≤ slack (expHi (timeFrac t)) y k) :
    4*log y/(y^2-1) + modeUpper (exp t - 1) y ≤ k := by
  let x := timeFrac t
  let a := exp t - 1
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hx : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hb : expHi x ≤ 2 := by
    unfold expHi
    linarith only [hx,pow_le_one₀ hl hx (n := 2),pow_le_one₀ hl hx (n := 3)]
  have ha : 0 ≤ a := sub_nonneg.mpr (one_le_exp_iff.mpr ht.1.le)
  have he := rem_mono ha (exp_bound ht) hb hy
  have h₀ : 0 < y := by linarith
  have hz : 0 < y^2-1 := by nlinarith
  have hd : 0 < y^2+12*y+9 := by positivity
  have hm := (le_div_iff₀ hd).mp (show log y - 1.0988 ≤ 3*(y^2-9)/(y^2+12*y+9) by
    linarith only [log_bound h₀ hu])
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 60*y^3*(y^2+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (mul_pos hz hd).le
  have hi : (k-(4*log y/(y^2-1)+modeUpper a y)) * (30*y^3*(y^2-1)*(y^2+12*y+9)) =
      (k-3)*30*y^3*(y^2-1)*(y^2+12*y+9) -
      60*y^3*(y^2+1)*(log y*(y^2+12*y+9)) -
      remNum a y*(y^2-1)*(y^2+12*y+9) := by
    unfold modeUpper remNum
    field_simp
    ring
  change 4*log y/(y^2-1)+modeUpper a y ≤ k
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < 30*y^3*(y^2-1)*(y^2+12*y+9) by positivity)
  rw [hi]
  unfold slack at hs
  linarith only [hs,h₁,h₂]

end Curve

theorem general_endpoint {C t : ℝ} (hc : 15/2 ≤ C) (ht : t ∈ interiorTime) :
    let x := timeFrac t
    let y := 46/25 + 5*x/2
    4*log y/(y^2-1) + modeUpper (exp t - 1) y ≤ generalK C t := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hy : 1 < 46/25+5*x/2 := by linarith
  apply (Curve.endpoint ht hy (by linarith) (Curve.general_pos hl hu)).trans
  have hx : 0 ≤ x*(1-x)*(3/20-x/25) := mul_nonneg
    (mul_nonneg hl (sub_nonneg.mpr hu)) (by linarith)
  change (15/2+17*x/8+x*(1-x)*(3/20-x/25))*0.69314 ≤ (C+17*x/8+x*(1-x)*(3/20-x/25))*log 2
  exact mul_le_mul (by linarith) (by linarith [log_two_gt_d9]) (by norm_num) (by linarith)

theorem regular_endpoint {t : ℝ} (ht : t ∈ interiorTime) :
    let x := timeFrac t
    let y := 46/25 + 2*x-x^2+x^3/2
    4*log y/(y^2-1) + modeUpper (exp t - 1) y ≤ regularK t := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hy : 1 < 46/25+2*x-x^2+x^3/2 := by nlinarith [show 0 ≤ x^3 by positivity]
  have hy' : 46/25+2*x-x^2+x^3/2 ≤ 9/2 := by nlinarith [pow_le_one₀ hl hu (n := 3)]
  apply (Curve.endpoint ht hy hy' (Curve.regular_pos hl hu)).trans
  have hm : 0 ≤ 1-(1-x)^5 := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  exact mul_le_mul_of_nonneg_left (show 0.69314 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ 15/2+11*x/10+3/20*(1-(1-x)^5) by linarith)

end FEI
