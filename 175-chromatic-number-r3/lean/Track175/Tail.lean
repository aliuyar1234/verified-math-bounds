module

public import Track175.Bessel

@[expose] public section

/-! Envelopes for all four kinds of terms of the scalar witness. Radii are
in thousandths, as in the integer data. -/
namespace Track175.Record
open Real Bessel

inductive Atom
  | scalar (d : ℕ)
  | pair (l r s : ℕ)
  | mixed (l r : ℕ)
  | square (l : ℕ)

def Atom.valid : Atom → Bool
  | .scalar d => decide (0 < d)
  | .pair l r s => decide (l ≤ 134 ∧ 48 ≤ r ∧ 48 ≤ s)
  | .mixed l r => decide (l ≤ 134 ∧ 48 ≤ r)
  | .square l => decide (l ≤ 134)

def delta (l : ℕ) := 2 + l*(l+1)

def Atom.envelope : Atom → ℕ × ℕ
  | .scalar d => (1, 17*d)
  | .pair _ r s => (1, (15*r)*(15*s))
  | .mixed l r => (24000 + delta l, (15*r)*24000)
  | .square l => (delta l * (48000 + delta l), 24000^2)

def Atom.atZero : Atom → ℤ
  | .scalar _ | .pair 0 _ _ => 1
  | _ => 0

def Atom.even : Atom → ℤ
  | .square l => if l%2 = 0 then 1 else 0
  | _ => 0

def Atom.odd : Atom → ℤ
  | .square l => if l%2 = 0 then 0 else 1
  | _ => 0

noncomputable section

def Atom.eval : Atom → ℝ → ℝ
  | .scalar d, t => sinc (d*t/1000)
  | .pair l r s, t => j l (r*t/1000) * j l (s*t/1000)
  | .mixed l r, t => j l (r*t/1000) * slope l t
  | .square l, t => slope l t ^ 2

def Atom.main (a : Atom) (t : ℝ) : ℝ := a.even * cos t ^ 2 + a.odd * sin t ^ 2

theorem Atom.origin (a : Atom) : a.eval 0 = (a.atZero : ℝ) := by
  cases a with
  | pair l r s => cases l <;> simp [eval, atZero]
  | _ => simp [eval, atZero]

theorem phase_sq (l : ℕ) (t : ℝ) :
    phase l t ^ 2 = (Atom.square l).main t := by
  induction l using Nat.twoStepInduction with
  | zero => simp [phase, Atom.main, Atom.even, Atom.odd]
  | one => simp [phase, cos_sub, Atom.main, Atom.even, Atom.odd]
  | more n h _ => rw [phase_two, neg_sq, h]; simp [Atom.main, Atom.even, Atom.odd]

theorem scalar_tail {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 17179 ≤ t) :
    |sinc (d*t/1000)| ≤ 1/(17*d) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : 0 < d*t/1000 := by
    have : 0 < t := by linarith
    positivity
  rw [sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) (by nlinarith)

theorem shell_tail {l r : ℕ} (hl : l ≤ 134) (hr : 48 ≤ r) {t : ℝ} (ht : 17179 ≤ t) :
    |j l (r*t/1000)| ≤ 1/(15*r) := by
  have hl' : (l : ℝ) ≤ 134 := by exact_mod_cast hl
  have hr' : (48 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  have hx : 17*r ≤ r*t/1000 := by nlinarith
  have hx' : 0 < r*t/1000 := by linarith
  have hc : (15*r : ℝ)^2 ≤ (r*t/1000)^2 - (l : ℝ)^2 := by
    have hu := pow_le_pow_left₀ (show (0 : ℝ) ≤ 17*r by positivity) hx 2
    have hv := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hl' 2
    nlinarith
  rw [le_div_iff₀ (by positivity : 0 < 15*(r : ℝ)),
    ← sq_le_sq₀ (by positivity) zero_le_one, mul_pow, sq_abs, one_pow, mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (bessel_bound l hx'.ne')

theorem slope_bound {l : ℕ} (hl : l ≤ 134) {t : ℝ} (ht : 17179 ≤ t) :
    |slope l t - phase l t| ≤ (delta l : ℝ)/24000 := by
  have hl' : (l : ℝ) ≤ 134 := by exact_mod_cast hl
  have h₁ : 2*(l : ℝ)^2 ≤ t^2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hl' 2]
  have h₂ : 0 < t := by linarith
  have h₃ : √2/t ≤ 1/12000 := by
    rw [div_le_div_iff₀ h₂ (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (slope_tail l h₂ h₁).trans ?_
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+(l : ℝ)*(l+1)/2)).trans_eq ?_
  unfold delta
  push_cast
  ring

theorem slope_abs {l : ℕ} (hl : l ≤ 134) {t : ℝ} (ht : 17179 ≤ t) :
    |slope l t| ≤ 1 + (delta l : ℝ)/24000 := by
  have h := abs_add_le (slope l t - phase l t) (phase l t)
  rw [sub_add_cancel] at h
  have hp : |phase l t| ≤ 1 := abs_cos_le_one _
  linarith [slope_bound hl ht]

theorem Atom.tail (a : Atom) (ha : a.valid = true) {t : ℝ} (ht : 17179 ≤ t) :
    0 < a.envelope.2 ∧
    |a.eval t - a.main t| ≤ (a.envelope.1 : ℝ) / a.envelope.2 := by
  cases a with
  | scalar d =>
    have hd : 0 < d := of_decide_eq_true ha
    simp only [envelope, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    exact ⟨by positivity, scalar_tail hd ht⟩
  | pair l r s =>
    obtain ⟨hl, hr, hs⟩ : l ≤ 134 ∧ 48 ≤ r ∧ 48 ≤ s := of_decide_eq_true ha
    simp only [envelope, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    have hr' : 0 < r := by omega
    have hs' : 0 < s := by omega
    rw [abs_mul]
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul (shell_tail hl hr ht) (shell_tail hl hs ht) (abs_nonneg _)
      (by positivity)).trans_eq (by rw [div_mul_div_comm, one_mul])
  | mixed l r =>
    obtain ⟨hl,hr⟩ : l ≤ 134 ∧ 48 ≤ r := of_decide_eq_true ha
    simp only [envelope, eval, main, even, odd, Int.cast_zero, zero_mul, zero_add, sub_zero]
    push_cast
    have hr' : 0 < r := by omega
    rw [abs_mul]
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul (shell_tail hl hr ht) (slope_abs hl ht) (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  | square l =>
    have hl : l ≤ 134 := of_decide_eq_true ha
    rw [← phase_sq, eval, sq_sub_sq, mul_comm, abs_mul]
    simp only [envelope]
    push_cast
    have hp : |phase l t| ≤ 1 := abs_cos_le_one _
    have hb : |slope l t + phase l t| ≤ 2 + (delta l : ℝ)/24000 := by
      linarith [abs_add_le (slope l t) (phase l t), slope_abs hl ht]
    refine ⟨by norm_num, ?_⟩
    exact (mul_le_mul (slope_bound hl ht) hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end Track175.Record
