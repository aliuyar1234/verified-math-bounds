module

public import FEI.Curvature

/-! The 3/10 elimination threshold on the fair cube. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Set
open scoped Classical
variable {a : Cube}

private theorem log_ratio {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 7/13) :
    log ((1+z)/(1-z)) ≤ 2.242*z := by
  have ht := log_div_le_sum_range_add hl (by linarith : z < 1) 5
  norm_num [Finset.sum_range_succ] at ht
  have h₀ : 0 < 1-z^2 := by nlinarith
  have h₁ : z^11 / (1-z^2) ≤ z * ((7/13)^10 / (1-(7/13)^2)) := by
    rw [← mul_div_assoc,pow_succ,mul_comm (z^10)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 10) hl)
      (by norm_num) (by nlinarith)
  have he (n : ℕ) : z^(n+1) ≤ z*(7/13)^n := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu n) hl
  linarith only [ht,h₁,he 2,he 4,he 6,he 8,hl]

private theorem ratio_bound {x : ℝ} (hl : 3/10 ≤ x) (hu : x ≤ 1) :
    -(1+x)*log x ≤ 2.242*(1-x) := by
  have hx : 0 < x := by linarith
  have h : 0 < 1+x := by positivity
  let z := (1-x)/(1+x)
  have hn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hu) h.le
  have ht : z ≤ 7/13 := (div_le_iff₀ h).mpr (by linarith)
  have he := log_ratio hn ht
  have hi : (1+z)/(1-z) = x⁻¹ := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    unfold z
    field_simp
    ring
  rw [hi,log_inv] at he
  unfold z at he
  rw [← mul_div_assoc,le_div_iff₀ h] at he
  linarith

private theorem singleton_bound {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    -G x ≤ (log (max (3/10) x) + 2.242) * (x - x^2) := by
  unfold G
  rw [log_pow]
  push_cast
  rcases le_total (3/10) x with h|h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (ratio_bound h hu) hl]
  rw [max_eq_left h]
  rcases hl.eq_or_lt with he|he
  · simp [← he]
  have hi := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<3/10) he)
  rw [log_div (by norm_num) he.ne'] at hi
  have hj := mul_le_mul_of_nonneg_left hi hl
  rw [mul_sub x (3/10/x),mul_div_cancel₀ _ he.ne'] at hj
  have ha := ratio_bound (x := 3/10) le_rfl (by norm_num)
  have hb : -2*x*log x ≤ (log (3/10)+2.242)*(1-x) := by
    linarith only [hj,mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1+x),h]
  linarith only [mul_le_mul_of_nonneg_left hb hl]

private theorem fair_coeff {a : ℝ} (hl : 3/10 ≤ a) (hu : a ≤ 1) :
    log a + 2.242 + (3 + log (1/a-1/6)) ≤ 15/2 * log 2 := by
  have hh : 0 < a := by linarith
  have hi : 0 < 1/a-1/6 := by
    have := (one_le_div hh).mpr hu
    linarith
  have he := log_le_sub_one_of_pos (mul_pos hh hi)
  rw [log_mul hh.ne' hi.ne',mul_sub,mul_one_div_cancel hh.ne'] at he
  linarith [log_two_gt_d9]

theorem fair_line {p u : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hmid : u ≤ (p - p^2) / max (3/10) p) :
    let r := 1/max (3/10) p - 1/6
    (-G p) + (2+log r-1/(6*r)) * (p-p^2) + 1/r*u ≤
      15/2 * log 2 * (p-p^2) := by
  let a := max (3/10) p
  let r := 1/a - 1/6
  have hl : 3/10 ≤ a := le_max_left _ _
  have hh : a ≤ 1 := max_le (by norm_num) hu
  have ha : 0 < a := by linarith
  have hr : 0 < r := by
    have := (one_le_div ha).mpr hh
    unfold r
    linarith
  have he : (2+log r-1/(6*r)) * (p-p^2) + 1/r*((p-p^2)/a) =
      (3+log r) * (p-p^2) := by
    have hz : 1/a = r + 1/6 := by unfold r; ring
    rw [show (p-p^2)/a = (p-p^2)*(1/a) by ring,hz]
    field_simp
    ring
  have h₁ := singleton_bound hp hu
  have h₂ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 1/r by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (fair_coeff hl hh) (show 0 ≤ p-p^2 by nlinarith)
  change -G p + (2+log r-1/(6*r)) * (p-p^2) + 1/r*u ≤ _
  change -G p ≤ (log a+2.242)*(p-p^2) at h₁
  change 1/r*u ≤ 1/r*((p-p^2)/a) at h₂
  change (log a+2.242+(3+log r))*(p-p^2) ≤ _ at h₃
  linarith only [he,h₁,h₂,h₃]

theorem mid_variance (u v : Fn a) :
    V (fair (bit ⊗ᶜ a)) (mux u v) = 1 - P (fair a) (midSign u v) a.nil := by
  rw [V_eq,mean_fair,avg_mux,P,ν_nil,mid_U,U_fair,U_fair,hat_nil,hat_nil]
  have h (f : Fn a) : avg (sign f) = 2*avg f - 1 := by unfold sign; rw [avg_sub,avg_mul,avg_const]
  rw [h,h]
  ring

theorem fair_pivotal_drop {u v : Fn a} (hu : Boolean u) (hv : Boolean v)
    (hmon : |avg v - avg u| = pivotMass (fair a) u v)
    (hh : 3/10 * V (fair (bit ⊗ᶜ a)) (mux u v) ≤ pivotMass (fair a) u v) :
    Hplus (fair (bit ⊗ᶜ a)) (mux u v) - (Hplus (fair a) u + Hplus (fair a) v)/2 ≤
      15/2 * (Delta (fair (bit ⊗ᶜ a)) (mux u v) - (Delta (fair a) u + Delta (fair a) v)/2) := by
  let p := pivotMass (fair a) u v
  let z := P (fair a) (midSign u v) a.nil
  have hz : 0 ≤ z := P_nn _ _ _
  have hn : 0 ≤ p := (abs_nonneg _).trans hmon.le
  have hm : p ≤ 1 := by
    change pivotMass (fair a) u v ≤ _
    rw [← hmon,abs_le]
    constructor <;> linarith [hu.bounds.1,hu.bounds.2,hv.bounds.1,hv.bounds.2]
  have he : (avg v - avg u)^2 = p^2 := by rw [← sq_abs,hmon]
  have hg : G (avg v - avg u) = G p := by unfold G; rw [he]
  have hx : 1 - p - z ≤ (p - p^2)/max (3/10) p := by
    rw [mid_variance] at hh
    change 3/10 * (1-z) ≤ p at hh
    rw [le_div_iff₀ (lt_max_of_lt_left (by norm_num : (0:ℝ)<3/10))]
    rcases le_total (3/10) p with h|h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  let r := 1/max (3/10) p - 1/6
  have hr : 5/6 ≤ r := by
    have H := (one_le_div (lt_max_of_lt_left (by norm_num : (0:ℝ)<3/10))).mpr
      (max_le (by norm_num) hm)
    unfold r
    linarith
  have HL := pivotal_line (fair a) hu hv (fair_support hr)
  have hc := fair_line hn hm hx
  have hf : (fair bit).val = (1/2:ℝ) := rfl
  have hvb : bitVar (fair bit) = 1 := by norm_num [bitVar,hf]
  rw [hvb,hf,mean_fair,mean_fair,he,hg,one_mul] at HL
  have hd := pivotal_deficit (fair bit) (fair a) u v
  rw [hf,J,hvb,mean_fair,mean_fair,he,one_mul] at hd
  apply le_of_mul_le_mul_right _ log2pos
  unfold nats at HL
  rw [fair]
  have hcc : -G p + (2+log r-1/(6*r)) * (p-p^2) + 1/r*(1-p-z) ≤
      15/2 * log 2 * (p-p^2) := hc
  unfold r p z at hcc
  unfold r p at HL
  unfold p at hd
  linarith only [HL,hcc,mul_le_mul_of_nonneg_right hd.le log2pos.le,
    mul_le_mul_of_nonneg_right hd.ge log2pos.le]

end FEI
