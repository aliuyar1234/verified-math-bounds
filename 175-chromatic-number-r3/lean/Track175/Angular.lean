module

public import Track175.Legendre
public import Track175.Bessel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Derivatives of the Legendre polynomials from the recurrence. -/
noncomputable section
namespace Track175.Legendre

open Real Set

def D (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x * D x n + (n+1 : ℝ) * P x n

theorem derivative_aux (x : ℝ) (n : ℕ) :
    x * D x (n+1) - D x n = (n+1 : ℝ) * P x (n+1) := by
  induction n with
  | zero => simp [P,D]
  | succ n ih =>
    rw [D, D]
    rw [D] at ih
    push_cast
    linarith [recurrence x n, congrArg (fun y : ℝ => y*x) ih]

theorem D_step (x : ℝ) (n : ℕ) :
    D x (n+2) - D x n = (2*n+3 : ℝ) * P x (n+1) := by
  rw [D]
  push_cast
  linarith [derivative_aux x n]

theorem P_step (x : ℝ) (n : ℕ) :
    P x (n+2) = ((2*n+3 : ℝ)*x*P x (n+1) - (n+1 : ℝ)*P x n) / (n+2 : ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, recurrence]

theorem hasDerivAt_P (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => P y n) (D x n) x := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const _ _
  | one => simpa [P, D] using hasDerivAt_id' x
  | more n h k =>
    have hu := ((((hasDerivAt_id' x).const_mul (2*n+3 : ℝ)).mul k).sub
      (h.const_mul (n+1 : ℝ))).div_const (n+2 : ℝ)
    simp_rw [P_step _ n]
    convert! hu using 1
    rw [eq_div_iff (by positivity)]
    linarith [congrArg (fun y : ℝ => (n+2 : ℝ)*y) (D_step x n),
      congrArg (fun y : ℝ => (2*n+3 : ℝ)*y) (derivative_aux x n)]

theorem continuous_P (l : ℕ) : Continuous (fun x => P x l) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_P x l).continuousAt

theorem vanishing_integral (l : ℕ) : (∫ x in (-1 : ℝ)..1, P x (l+1)) = 0 := by
  have hh (x : ℝ) (_ : x ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun y => P y (l+2) - P y l) ((2*l+3 : ℝ)*P x (l+1)) x := by
    rw [← D_step x l]
    exact (hasDerivAt_P x (l+2)).sub (hasDerivAt_P x l)
  have hc : Continuous (fun x => (2*l+3 : ℝ)*P x (l+1)) :=
    continuous_const.mul (continuous_P _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [endpoint (by norm_num : |(1 : ℝ)| = 1),
    endpoint (by norm_num : |(-1 : ℝ)| = 1), Nat.add_mod_right, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

end Track175.Legendre
