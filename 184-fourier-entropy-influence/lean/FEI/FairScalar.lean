module

public import FEI.Entropy

@[expose] public section
noncomputable section
namespace FEI
open Finset Real

def fairConstant := log (24 + 2 * exp 1) / log 2

private def L6 (x : ℝ) := x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6

private theorem series6 (x : ℝ) :
    (∑ i ∈ range 6, x ^ (i + 1) / ((i : ℝ) + 1)) = L6 x := by
  norm_num [Finset.sum_range_succ,L6]

private theorem near_log {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    |L6 x + log (1-x)| ≤ x^7 / (1-x) := by
  have H := abs_log_sub_add_sum_range_le (by rwa [abs_of_nonneg hx] : |x| < 1) 6
  rw [abs_of_nonneg hx,series6] at H
  exact H

private theorem log92 : -0.083383 < log 0.92 ∧ log 0.92 < -0.08338 := by
  have H := near_log (x := 0.08) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.08 = 0.92 by norm_num] at H
  unfold L6 at H
  constructor <;> linarith [(abs_le.mp H).1,(abs_le.mp H).2]

theorem fair_constant_bounds : 4.878 ≤ fairConstant ∧ fairConstant < 4.88 := by
  have l₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have he : log 32 = 5 * log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num,log_pow]; norm_num
  have h₁ : -0.084 < log 0.9198 := by
    have H := near_log (x := 0.0802) (by norm_num) (by norm_num)
    rw [show (1:ℝ)-0.0802 = 0.9198 by norm_num] at H
    unfold L6 at H
    linarith [(abs_le.mp H).1]
  unfold fairConstant
  constructor
  · rw [le_div_iff₀ l₂]
    have h := log_le_log (by norm_num : (0:ℝ) < 32*0.9198)
      (by linarith [exp_one_gt_d9] : (32:ℝ)*0.9198 ≤ 24+2*exp 1)
    rw [log_mul (by norm_num) (by norm_num),he] at h
    linarith [log_two_gt_d9]
  · rw [div_lt_iff₀ l₂]
    have h := log_le_log (by positivity : (0:ℝ) < 24+2*exp 1)
      (by linarith [exp_one_lt_d9] : (24:ℝ)+2*exp 1 ≤ 32*0.92)
    rw [log_mul (by norm_num) (by norm_num),he] at h
    linarith [log_two_lt_d9,log92.2]

private theorem tangent {x : ℝ} (hx : 0 < x) :
    -x * log x ≤ 0.23 + 0.46968*x := by
  have hc : -1.46968 < log 0.23 := by
    have H := log_mul (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (0.23:ℝ) ≠ 0)
    rw [log_four,show (4:ℝ)*0.23=0.92 by norm_num] at H
    linarith [log_two_lt_d9, log92.1]
  have h := log_le_sub_one_of_pos (show 0 < 0.23/x by positivity)
  rw [log_div (by norm_num) hx.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (0.23/x),mul_div_cancel₀ _ hx.ne'] at he
  linarith only [he,mul_lt_mul_of_pos_right hc hx]

private theorem upper_log_piece {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    -(1-x)^2 * log (1-x) ≤ (1-x)^2 * L6 x + (1-x)*x^7 := by
  have he := (abs_le.mp (near_log hx hu)).1
  have h := mul_le_mul_of_nonneg_left he (sq_nonneg (1-x))
  have hz : (1-x)^2 * -(x^7/(1-x)) = -(1-x)*x^7 := by
    have := sub_pos.mpr hu
    field_simp
  rw [hz] at h
  linarith only [h]

private theorem lower_log_piece {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x)^2 * log (1-x) ≤ -(1-x)^2 * L6 x := by
  rcases hu.eq_or_lt with h|h
  · simp [h]
  have H := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx] : |x| < 1)
  have he := H.summable.sum_le_tsum (range 6) (fun i _ => by positivity)
  rw [H.tsum_eq,series6] at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1-x))]

private def poly (p : ℝ) :=
  3714423/25000000 - 2917/2500*p + 2*p^2 + 7/6*p^3 + p^4 + 31/30*p^5 -
     94/5*p^6 + 133/3*p^7

set_option maxHeartbeats 1500000 in
private theorem poly_pos {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) : 0 ≤ poly p := by
  rcases le_total p 0.23 with h|h
  · have hl : 0 ≤ p - 0/1 := by linarith
    have hr : 0 ≤ 23/100 - p := by linarith
    have he : poly p =
      (14857692000000/3404825447) * (23/100 - p)^7 * (p - 0/1)^0 +
      (77167444000000/3404825447) * (23/100 - p)^6 * (p - 0/1)^1 +
      (161573132000000/3404825447) * (23/100 - p)^5 * (p - 0/1)^2 +
      (515378110000000/10214476341) * (23/100 - p)^4 * (p - 0/1)^3 +
      (285146983000000/10214476341) * (23/100 - p)^3 * (p - 0/1)^4 +
      (74065391633000/10214476341) * (23/100 - p)^2 * (p - 0/1)^5 +
      (6772831852040/10214476341) * (23/100 - p)^1 * (p - 0/1)^6 +
      (719295003491/10214476341) * (23/100 - p)^0 * (p - 0/1)^7 := by unfold poly; ring
    rw [he]
    positivity
  · have hl : 0 ≤ p - 23/100 := by linarith
    have hr : 0 ≤ 1/2 - p := by linarith
    have he : poly p =
      (719295003491/31381059609) * (1/2 - p)^7 * (p - 23/100)^0 +
      (2995077878990/31381059609) * (1/2 - p)^6 * (p - 23/100)^1 +
      (23249351091500/10460353203) * (1/2 - p)^5 * (p - 23/100)^2 +
      (343165361125000/31381059609) * (1/2 - p)^4 * (p - 23/100)^3 +
      (719711691250000/31381059609) * (1/2 - p)^3 * (p - 23/100)^4 +
      (259426569500000/10460353203) * (1/2 - p)^2 * (p - 23/100)^5 +
      (440391707000000/31381059609) * (1/2 - p)^1 * (p - 23/100)^6 +
      (107521826000000/31381059609) * (1/2 - p)^0 * (p - 23/100)^7 := by unfold poly; ring
    rw [he]
    positivity

def toll (p : ℝ) :=
  log 2 * 4*p*(1-p) + ent (p^2) + ent ((1-p)^2) - ent ((1-2*p)^2)/2

set_option maxHeartbeats 800000 in
private theorem small_toll {p : ℝ} (hl : 0 ≤ p) (hu : p ≤ 1/2) :
    toll p ≤ 4.878 * log 2 * p := by
  rcases hl.eq_or_lt with h|h
  · simp [← h,toll,ent]
  have h₀ := mul_le_mul_of_nonneg_left (tangent h) hl
  have h₁ := upper_log_piece hl (by linarith)
  have h₂ := lower_log_piece (x := 2*p) (by linarith) (by linarith)
  have h₃ := mul_nonneg hl (poly_pos hl hu)
  have h₄ := mul_le_mul_of_nonneg_left (show 0.69314 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ p * (0.878 + 4*p) by positivity)
  unfold toll ent
  simp only [log_pow, Nat.cast_ofNat]
  unfold L6 at h₁ h₂
  unfold poly at h₃
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem toll_le {p : ℝ} (hl : 0 ≤ p) (hu : p ≤ 1) : toll p ≤ 4.878 * log 2 * p := by
  rcases le_total p (1/2) with h|h
  · exact small_toll hl h
  have he : toll p = toll (1-p) := by
    unfold toll
    rw [sub_sub_cancel,show (1-2*(1-p))^2 = (1-2*p)^2 by ring]
    ring
  rw [he]
  apply le_trans (small_toll (sub_nonneg.mpr hu) (by linarith))
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (by norm_num) (log_pos (by norm_num : (1:ℝ) < 2)).le)
end FEI
