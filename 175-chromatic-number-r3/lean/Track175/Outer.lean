module

public import Track175.Series

@[expose] public section

/-! A sharper threshold from the discrete Bessel energy. This keeps more
of the positive denominator in the shell bound and uses the actual radius
in the scalar bound. -/
namespace Track175.Record
open Real Bessel
set_option maxHeartbeats 1000000

def Atom.outer : Atom → ℕ × ℕ
  | .scalar d => (5, 68*d)
  | .pair _ r s => (100, (133*r)*(133*s))
  | .mixed l r => (10*(19200 + delta l), (133*r)*19200)
  | .square l => (delta l * (38400 + delta l), 19200^2)

def outerCost (a : Atom) (c : ℤ) := (c.natAbs * a.outer.1) / a.outer.2 + 1

noncomputable section

theorem outer_scalar {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 13600 ≤ t) :
    |sinc (d*t/1000)| ≤ 5/(68*d) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : 0 < d*t/1000 := by
    have : 0 < t := by linarith
    positivity
  rw [sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  rw [div_le_div_iff₀ hx (by positivity)]
  nlinarith [mul_le_of_le_one_left (by positivity : 0 ≤ 68*(d:ℝ)) (abs_sin_le_one (d*t/1000))]

theorem outer_shell {l r : ℕ} (hl : l ≤ 134) (hr : 48 ≤ r) {t : ℝ} (ht : 13600 ≤ t) :
    |j l (r*t/1000)| ≤ 10/(133*r) := by
  have hl' : (l : ℝ) ≤ 134 := by exact_mod_cast hl
  have hr' : (48 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  have hx : (68/5)*r ≤ r*t/1000 := by nlinarith
  have hx' : 0 < r*t/1000 := by linarith
  have hc : ((133/10)*r : ℝ)^2 ≤ (r*t/1000)^2 - (l : ℝ)^2 := by
    have hu := pow_le_pow_left₀ (show (0 : ℝ) ≤ (68/5)*r by positivity) hx 2
    have hv := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hl' 2
    nlinarith
  rw [show (10:ℝ)/(133*r) = 1/(133/10*r) by ring,
    le_div_iff₀ (by positivity : 0 < 133/10*(r : ℝ)),
    ← sq_le_sq₀ (by positivity) zero_le_one, mul_pow, sq_abs, one_pow, mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (bessel_bound l hx'.ne')

theorem outer_slope_bound {l : ℕ} (hl : l ≤ 134) {t : ℝ} (ht : 13600 ≤ t) :
    |slope l t - phase l t| ≤ (delta l : ℝ)/19200 := by
  have hl' : (l : ℝ) ≤ 134 := by exact_mod_cast hl
  have h₁ : 2*(l : ℝ)^2 ≤ t^2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hl' 2]
  have h₂ : 0 < t := by linarith
  have h₃ : √2/t ≤ 1/9600 := by
    rw [div_le_div_iff₀ h₂ (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (slope_tail l h₂ h₁).trans ?_
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+(l : ℝ)*(l+1)/2)).trans_eq ?_
  unfold delta
  push_cast
  ring

theorem outer_slope_abs {l : ℕ} (hl : l ≤ 134) {t : ℝ} (ht : 13600 ≤ t) :
    |slope l t| ≤ 1 + (delta l : ℝ)/19200 := by
  have h := abs_add_le (slope l t - phase l t) (phase l t)
  rw [sub_add_cancel] at h
  have hp : |phase l t| ≤ 1 := abs_cos_le_one _
  linarith [outer_slope_bound hl ht]

theorem Atom.outer_error (a : Atom) (ha : a.valid = true) {t : ℝ} (ht : 13600 ≤ t) :
    0 < a.outer.2 ∧
    |a.eval t - a.main t| ≤ (a.outer.1 : ℝ) / a.outer.2 := by
  cases a with
  | scalar d =>
    have hd : 0 < d := of_decide_eq_true ha
    simp only [outer, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    exact ⟨by positivity, outer_scalar hd ht⟩
  | pair l r s =>
    obtain ⟨hl, hr, hs⟩ : l ≤ 134 ∧ 48 ≤ r ∧ 48 ≤ s := of_decide_eq_true ha
    simp only [outer, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    have hr' : 0 < r := by omega
    have hs' : 0 < s := by omega
    rw [abs_mul]
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul (outer_shell hl hr ht) (outer_shell hl hs ht) (abs_nonneg _)
      (by positivity)).trans_eq (by rw [div_mul_div_comm]; norm_num)
  | mixed l r =>
    obtain ⟨hl,hr⟩ : l ≤ 134 ∧ 48 ≤ r := of_decide_eq_true ha
    simp only [outer, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    have hr' : 0 < r := by omega
    rw [abs_mul]
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul (outer_shell hl hr ht) (outer_slope_abs hl ht) (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  | square l =>
    have hl : l ≤ 134 := of_decide_eq_true ha
    rw [← phase_sq, eval, sq_sub_sq, mul_comm, abs_mul]
    simp only [outer]
    push_cast
    have hp : |phase l t| ≤ 1 := abs_cos_le_one _
    have hb : |slope l t + phase l t| ≤ 2 + (delta l : ℝ)/19200 := by
      linarith [abs_add_le (slope l t) (phase l t), outer_slope_abs hl ht]
    refine ⟨by norm_num, ?_⟩
    exact (mul_le_mul (outer_slope_bound hl ht) hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end Track175.Record
