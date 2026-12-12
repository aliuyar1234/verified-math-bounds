module

public import FEI.GapJump

/-! Integer upper certificates for gap increments, in billionths of a nat.
For the odd gaps from seven on, the power series has argument 3/(2d+3).
Six terms and a geometric remainder suffice. -/
@[expose] public section
noncomputable section
namespace FEI
open Real

def jumpNum (z : ℕ) :=
  (((((10395*z+31185)*z+168399)*z+1082565)*z+7577955)*z+55801305)*z+11048658390

def jumpCheck (d j : ℕ) : Bool :=
  if d = 1 then decide (1098612289 ≤ j)
  else if d = 2 then decide (693147181 ≤ j)
  else if d = 3 then decide (1386294362 ≤ j)
  else if d = 5 then decide (470003631 ≤ j)
  else if d%2 = 0 then true
  else
    let y := 2*d+3
    decide (2000000000 * jumpNum (y*y) ≤ j * (3465*y^13))

private theorem jump_log {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    log ((1+x)/(1-x)) ≤ 2*(x+x^3/3+x^5/5+x^7/7+x^9/9+x^11/11+2*x^13) := by
  have hh : 1/2 ≤ 1-x^2 := by nlinarith
  have ht : x^13/(1-x^2) ≤ 2*x^13 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x^13 by positivity)]
  have he := log_div_le_sum_range_add hl (by linarith) 6
  norm_num [Finset.sum_range_succ] at he
  linarith only [he,ht]

set_option maxHeartbeats 600000 in
private theorem jump_rational {d j : ℕ} (hd : 7 ≤ d)
    (hj : 2000000000 * jumpNum ((2*d+3)*(2*d+3)) ≤ j * (3465*(2*d+3)^13)) :
    log (1+3/(d:ℝ)) ≤ (j:ℝ)/1000000000 := by
  let y : ℝ := 2*d+3
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hy : 0 < y := by unfold y; positivity
  have hu : 3/y ≤ 1/2 := (div_le_iff₀ hy).mpr (by unfold y; linarith)
  have he : (1+3/y)/(1-3/y) = 1+3/(d:ℝ) := by
    rw [div_eq_iff (by linarith : 1-3/y ≠ 0)]
    unfold y
    field_simp
    ring
  rw [← he]
  apply (jump_log (by positivity) hu).trans
  have hc := Nat.cast_le (α := ℝ) |>.mpr hj
  unfold jumpNum at hc
  push_cast at hc
  change 2000000000 * ((((((10395*(y*y)+31185)*(y*y)+168399)*(y*y)+1082565)*(y*y)+7577955)*(y*y)+55801305)*(y*y)+11048658390) ≤
    (j:ℝ) * (3465*y^13) at hc
  field_simp
  linarith only [hc]

theorem jumpCheck_sound {d j : ℕ} (h : jumpCheck d j = true) :
    gapJump d ≤ (j:ℝ)/1000000000 := by
  by_cases h₀ : d = 0
  · rw [h₀,gapJump,Nat.zero_sub,div_self (qGap_pos 0).ne',log_one]
    positivity
  by_cases h₁ : d = 1
  · subst d
    simp [jumpCheck] at h
    rw [gapJump_one]
    linarith only [log_three_lt_d9,show (1098612289:ℝ) ≤ j by exact_mod_cast h]
  by_cases h₂ : d = 2
  · subst d
    simp [jumpCheck] at h
    rw [gapJump_two]
    linarith only [log_two_lt_d9,show (693147181:ℝ) ≤ j by exact_mod_cast h]
  by_cases h₃ : d = 3
  · subst d
    simp [jumpCheck] at h
    rw [gapJump_three,log_four]
    linarith only [log_two_lt_d9,show (1386294362:ℝ) ≤ j by exact_mod_cast h]
  by_cases he : d%2 = 0
  · rw [gapJump_even (by omega) he]
    positivity
  rw [gapJump_odd (by omega) (by omega)]
  by_cases h₅ : d = 5
  · subst d
    simp [jumpCheck] at h
    rw [show (1:ℝ)+3/(↑(5:ℕ):ℝ) = 2^3/5 by norm_num,
      log_div (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_five_gt_d9,
      show (470003631:ℝ) ≤ j by exact_mod_cast h]
  apply jump_rational (by omega : 7 ≤ d)
  simpa only [jumpCheck,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₅,ite_eq_right he,
    decide_eq_true_eq] using h

end FEI
