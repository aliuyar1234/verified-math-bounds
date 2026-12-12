module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Legendre multipliers, including the two endpoints, the decreasing
energy of consecutive terms and the accumulated error of a perturbed
three-term recurrence. -/
noncomputable section
namespace Track175.Legendre
open Real

def next (x : ℝ) (l : ℕ) (u v : ℝ) :=
  x*v + ((l : ℝ)+1)/(l+2) * (x*v-u)

def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | l+2 => next x l (P x l) (P x (l+1))

theorem recurrence (x : ℝ) (l : ℕ) :
    (l+2 : ℝ) * P x (l+2) =
      (2*l+3 : ℝ)*x*P x (l+1) - (l+1 : ℝ)*P x l := by
  rw [P, next]
  have h : (0 : ℝ) < l+2 := by positivity
  field_simp
  ring

theorem endpoint {x : ℝ} (hx : |x| = 1) (l : ℕ) : P x l = x^(l%2) := by
  have he : x^2 = 1 := by rw [← sq_abs, hx, one_pow]
  induction l using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h k =>
    have hv : x * P x (n+1) = P x n := by
      rw [h,k]
      by_cases hn : n%2 = 0
      · rw [show (n+1)%2 = 1 by omega, hn, pow_one, pow_zero, ← sq, he]
      · rw [show (n+1)%2 = 0 by omega, show n%2 = 1 by omega, pow_zero, pow_one, mul_one]
    rw [P, next, hv, sub_self, mul_zero, add_zero, h, Nat.add_mod_right]

def energy (x u v : ℝ) := u^2 + (v - x*u)^2/(1-x^2)

theorem denominator {x : ℝ} (hx : |x| < 1) : 0 < 1-x^2 := by
  nlinarith [sq_abs x, abs_nonneg x]

theorem swap {x : ℝ} (hx : |x| < 1) (u v : ℝ) : energy x u v = energy x v u := by
  have := denominator hx
  unfold energy
  field_simp
  ring

theorem dominates {x : ℝ} (hx : |x| < 1) (u v : ℝ) : u^2 ≤ energy x u v :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (denominator hx).le)

theorem contract {x : ℝ} (hx : |x| < 1) (l : ℕ) (u v : ℝ) :
    energy x v (next x l u v) ≤ energy x u v := by
  rw [swap hx u v]
  unfold energy next
  rw [add_sub_cancel_left, mul_pow, ← neg_sub u (x*v), neg_sq]
  have hq : ((l : ℝ)+1)/(l+2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hs : (((l : ℝ)+1)/(l+2))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity) hq 2
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) hs) (denominator hx).le)

theorem antitone_energy {x : ℝ} (hx : |x| < 1) :
    Antitone (fun l : ℕ => energy x (P x l) (P x (l+1))) := by
  apply antitone_nat_of_succ_le
  intro l
  exact contract hx l _ _

theorem tail {x : ℝ} (hx : |x| < 1) {l n : ℕ} (hn : l ≤ n) :
    (P x n)^2 ≤ energy x (P x l) (P x (l+1)) :=
  (dominates hx _ _).trans (antitone_energy hx hn)

theorem bounded {x : ℝ} (hx : |x| ≤ 1) (l : ℕ) : |P x l| ≤ 1 := by
  rcases hx.eq_or_lt with he | h
  · rw [endpoint he, abs_pow, he, one_pow]
  · have hh := tail h (Nat.zero_le l)
    simp [energy, P] at hh
    nlinarith [sq_abs (P x l), abs_nonneg (P x l)]

/-- A perturbation in the last coordinate adds at most b to the energy
norm when its absolute value is at most b times the denominator's square root. -/
theorem perturb {x u v a b e : ℝ} (hx : |x| < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (huv : energy x u v ≤ a^2) (he : e^2 ≤ (1-x^2)*b^2) :
    energy x u (v+e) ≤ (a+b)^2 := by
  have hd := denominator hx
  have hr : (v-x*u)^2 ≤ (1-x^2)*a^2 := by
    have hh := (le_add_of_nonneg_left (sq_nonneg u)).trans huv
    have := (div_le_iff₀ hd).mp hh
    linarith
  have hc : (v-x*u)*e ≤ (1-x^2)*a*b := by
    have h := mul_le_mul hr he (sq_nonneg e) (mul_nonneg hd.le (sq_nonneg a))
    have hg : ((v-x*u)*e)^2 ≤ ((1-x^2)*a*b)^2 := by
      rw [mul_pow]; exact h.trans_eq (by ring)
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      (by rw [sq_abs]; exact hg))
  unfold energy at huv ⊢
  rw [← le_sub_iff_add_le', div_le_iff₀ hd] at huv ⊢
  linarith

/-- Error budget for a sequence in the same units as scale times P. -/
theorem error_energy {x S b : ℝ} (hx : |x| < 1) (hb : 0 ≤ b) (q : ℕ → ℝ)
    (hq₀ : q 0 = S) (hq₁ : (q 1 - S*x)^2 ≤ (1-x^2)*b^2)
    (step : ∀ l, (q (l+2) - next x l (q l) (q (l+1)))^2 ≤ (1-x^2)*b^2) (n : ℕ) :
    energy x (q n - S*P x n) (q (n+1) - S*P x (n+1)) ≤ (((n : ℝ)+1)*b)^2 := by
  induction n with
  | zero =>
    simp [energy, P, hq₀]
    exact (div_le_iff₀ (denominator hx)).mpr (by linarith)
  | succ n ih =>
    have hc := (contract hx n _ _).trans ih
    have hh := perturb hx (by positivity) hb hc (step n)
    rw [show next x n (q n - S*P x n) (q (n+1) - S*P x (n+1)) +
        (q (n+2) - next x n (q n) (q (n+1))) = q (n+2) - S*P x (n+2) by
          rw [P]; unfold next; ring] at hh
    push_cast
    exact hh.trans_eq (by ring)

end Track175.Legendre
