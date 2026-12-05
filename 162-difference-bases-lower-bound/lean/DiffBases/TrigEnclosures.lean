import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace DiffBases.Trig

open Real Set

/-- Derivatives of the sine at the origin have period four. -/
def sineCoeff (j : ℕ) : ℤ := if j % 2 = 0 then 0 else (-1)^(j/2)

private theorem sineCoeff_eq (j : ℕ) : iteratedDeriv j sin 0 = (sineCoeff j : ℝ) := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have e : j = 2*(j/2) := by omega
    rw [e,iteratedDeriv_even_sin]
    simp [sineCoeff]
  · have e : j = 2*(j/2)+1 := by omega
    conv_lhs => rw [e, iteratedDeriv_odd_sin]
    simp [sineCoeff,h]

def sineTaylor (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), (sineCoeff j : ℚ) * x^j / j.factorial

theorem sineTaylor_error (n : ℕ) (q : ℚ) :
    |sin q - (sineTaylor n q : ℝ)| ≤ |(q : ℝ)|^(n+1)/(n+1).factorial := by
  by_cases h : q = 0
  · subst q
    simp [sineTaylor, Finset.sum_range_succ',sineCoeff]
  have hq : (0 : ℝ) ≠ q := by exact_mod_cast Ne.symm h
  let s := uIcc (0:ℝ) q
  have hc : ContDiff ℝ (n + 1 : ℕ) sin := contDiff_sin
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hq hc.contDiffOn
  have ht : taylorWithinEval sin n s 0 q = (sineTaylor n q : ℝ) := by
    rw [taylor_within_apply]
    unfold sineTaylor
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hq)
      (contDiff_sin.contDiffAt) (left_mem_uIcc),sineCoeff_eq]
    simp [smul_eq_mul,div_eq_mul_inv]
    ring
  change _ - taylorWithinEval sin n s 0 q = _ at he
  rw [← ht, he, abs_div, abs_mul, abs_pow,sub_zero, abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial : ℝ))]
  gcongr
  simpa using mul_le_mul_of_nonneg_right (abs_iteratedDeriv_sin_le_one (n+1) y) (abs_nonneg (q:ℝ) |> fun hq' => pow_nonneg hq' (n+1))

/-- Period reduction uses a rational lower endpoint for pi and a separately paid error. -/
def piLo : ℚ := 314159265358979323846/100000000000000000000

def reduced (q : ℚ) (k : ℕ) := q - (k:ℚ)*2*piLo

def sineUpper (n k : ℕ) (q : ℚ) : ℚ :=
  let z := reduced q k
  sineTaylor n z + |z|^(n+1)/(n+1).factorial + (2*k:ℚ)/100000000000000000000

theorem sineUpper_sound (n k : ℕ) (q : ℚ) : sin q ≤ (sineUpper n k q : ℝ) := by
  let z := reduced q k
  have hp : |π - (piLo : ℝ)| ≤ 1/100000000000000000000 := by
    norm_num [piLo,abs_le]
    constructor <;> linarith [pi_gt_d20,pi_lt_d20]
  have hz : (z : ℝ) = (q:ℝ) - (k:ℝ)*2*(piLo:ℝ) := by simp [z,reduced]
  have harg : |((q:ℝ) - k*(2*π)) - z| ≤ (2*k:ℝ)/100000000000000000000 := by
    rw [hz,show (q:ℝ) - k*(2*π) - (q - k*2*(piLo:ℝ)) = -((2*k)*(π-(piLo:ℝ))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*k:ℝ))]
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2*k:ℝ))]
  have hh := (abs_sin_sub_sin_le ((q:ℝ)-k*(2*π)) z).trans harg
  rw [sin_sub_nat_mul_two_pi] at hh
  have h1 := le_of_abs_le hh
  have h2 := le_of_abs_le (sineTaylor_error n z)
  unfold sineUpper
  push_cast
  change sin q ≤ (sineTaylor n z : ℝ) + |(z:ℝ)|^(n+1)/(n+1).factorial + _
  linarith

end DiffBases.Trig
