import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Set

namespace Bloch

private theorem rolle {p : ℝ[X]} {a b : ℝ} (hab : a < b) (ha : p.eval a = 0)
    (hb : p.eval b = 0) : ∃ t ∈ Ioo a b, p.derivative.eval t = 0 :=
  exists_hasDerivAt_eq_zero hab p.continuousOn (ha.trans hb.symm) (fun x _ => p.hasDerivAt x)

/-- A polynomial with double roots at 0 and 1 and another root strictly
between them has a zero of its fourth derivative in the open interval. -/
private theorem repeated_rolle {p : ℝ[X]} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) (hx0 : p.eval x = 0)
    (d0 : p.derivative.eval 0 = 0) (d1 : p.derivative.eval 1 = 0) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (derivative^[4] p).eval c = 0 := by
  obtain ⟨a, ha, da⟩ := rolle hx.1 h0 hx0
  obtain ⟨b, hb, db⟩ := rolle hx.2 hx0 h1
  obtain ⟨u, hu, du⟩ := rolle ha.1 d0 da
  obtain ⟨v, hv, dv⟩ := rolle (ha.2.trans hb.1) da db
  obtain ⟨w, hw, dw⟩ := rolle hb.2 db d1
  obtain ⟨i, hi, di⟩ := rolle (hu.2.trans hv.1) du dv
  obtain ⟨j, hj, dj⟩ := rolle (hv.2.trans hw.1) dv dw
  obtain ⟨c, hc, dc⟩ := rolle (hi.2.trans hj.1) di dj
  exact ⟨c, ⟨hu.1.trans (hi.1.trans hc.1), hc.2.trans (hj.2.trans hw.2)⟩, dc⟩

private noncomputable def nodal : ℝ[X] := X^4 - C 2 * X^3 + X^2

private theorem nodal_eval (t : ℝ) : nodal.eval t = t^2*(1-t)^2 := by
  simp [nodal]
  ring

private theorem nodal_fourth : derivative^[4] nodal = C 24 := by
  norm_num [nodal, Function.iterate_succ_apply', derivative_X_pow,
    derivative_C_mul, derivative_sub, derivative_add, ← C_mul]

/-- Cubic Hermite remainder in the unit coordinate. For any polynomial
vanishing to order two at both endpoints the constant is 1/(24·16). -/
theorem hermite_error {p : ℝ[X]} {M u : ℝ} (hu : u ∈ Icc 0 1)
    (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 0)
    (hd0 : p.derivative.eval 0 = 0) (hd1 : p.derivative.eval 1 = 0)
    (hM : 0 ≤ M) (h4 : ∀ t ∈ Ioo (0 : ℝ) 1, |(derivative^[4] p).eval t| ≤ M) :
    |p.eval u| ≤ M / 384 := by
  rcases hu.1.eq_or_lt with he | h0
  · rw [← he, hp0, abs_zero]; positivity
  rcases hu.2.eq_or_lt with he | h1
  · rw [he, hp1, abs_zero]; positivity
  let k := u^2 * (1-u)^2
  have hk : 0 < k := mul_pos (sq_pos_of_pos h0) (sq_pos_of_pos (sub_pos.mpr h1))
  have hk₁ : k ≤ 1 / 16 := by
    have H : u * (1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    have hh := pow_le_pow_left₀ (mul_nonneg h0.le (sub_nonneg.mpr h1.le)) H 2
    dsimp [k]; nlinarith only [hh]
  let A := p.eval u / k
  let Q := p - C A * nodal
  have n0 : nodal.derivative.eval 0 = 0 := by norm_num [nodal, derivative_X_pow, derivative_C_mul]
  have n1 : nodal.derivative.eval 1 = 0 := by norm_num [nodal, derivative_X_pow, derivative_C_mul]
  obtain ⟨t, ht, h⟩ := repeated_rolle (p := Q) ⟨h0,h1⟩
    (by simp [Q, nodal_eval, hp0]) (by simp [Q, nodal_eval, hp1])
    (by simp only [Q, eval_sub, eval_mul, eval_C, nodal_eval]; change p.eval u - A*k = 0
        rw [show A*k = p.eval u from div_mul_cancel₀ _ hk.ne', sub_self])
    (by simp [Q, hd0, n0]) (by simp [Q, hd1, n1])
  simp only [Q, iterate_derivative_sub, iterate_derivative_C_mul, nodal_fourth, eval_sub,
    eval_mul, eval_C, sub_eq_zero] at h
  have bound := h4 t ht
  rw [h, abs_mul] at bound
  norm_num at bound
  have hab : |p.eval u| = |A| * k := by
    rw [← abs_of_pos hk, ← abs_mul, show A*k = p.eval u from div_mul_cancel₀ _ hk.ne']
  rw [hab]
  nlinarith only [bound, mul_le_mul_of_nonneg_left hk₁ (abs_nonneg A)]

/-- Cubic Bernstein polynomial, stored in powers of the unit coordinate. -/
noncomputable def cubic (a b c d : ℝ) : ℝ[X] :=
  C a + C (3*(b-a))*X + C (3*(a-2*b+c))*X^2 + C (-a+3*b-3*c+d)*X^3

theorem cubic_eval (a b c d t : ℝ) : (cubic a b c d).eval t =
    a*(1-t)^3 + 3*b*t*(1-t)^2 + 3*c*t^2*(1-t) + d*t^3 := by
  simp [cubic]
  ring

private theorem cubic_fourth (a b c d : ℝ) : derivative^[4] (cubic a b c d) = 0 := by
  simp [cubic, Function.iterate_succ_apply']

/-- These are the four actual Bernstein controls, including the two
one-third endpoint derivative corrections, for any radial polynomial. -/
theorem cubic_hermite_bound (p : ℝ[X]) {u M : ℝ} (hu : u ∈ Icc 0 1) (hm : 0 ≤ M)
    (h4 : ∀ t ∈ Ioo (0 : ℝ) 1, |(derivative^[4] p).eval t| ≤ M) :
    |p.eval u - (cubic (p.eval 0) (p.eval 0 + p.derivative.eval 0 / 3)
      (p.eval 1 - p.derivative.eval 1 / 3) (p.eval 1)).eval u| ≤ M/384 := by
  let c := cubic (p.eval 0) (p.eval 0 + p.derivative.eval 0 / 3)
      (p.eval 1 - p.derivative.eval 1 / 3) (p.eval 1)
  change |p.eval u - c.eval u| ≤ M / 384
  rw [← eval_sub]
  apply hermite_error (p := p - c) hu
  · simp [c, cubic_eval]
  · simp [c, cubic_eval]
  · simp [c, cubic]
    ring
  · simp [c, cubic]
    ring
  · exact hm
  · simpa only [c, iterate_derivative_sub, cubic_fourth, sub_zero] using h4

end Bloch
