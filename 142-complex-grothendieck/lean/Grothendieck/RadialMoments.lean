import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory

namespace Grothendieck.Radial

/-- An unnormalized radial monomial moment on one bin. -/
noncomputable def moment (a b : ℝ) (d : ℕ) : ℝ :=
  ∫ r in a..b, r^d * Real.exp (-(r^2))

/-- The antiderivative of the finite exponential expansion, at both endpoints. -/
def center (a b : ℚ) (d n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1 : ℚ)^j / j.factorial *
    ((b^(d+2*j+1) - a^(d+2*j+1)) / (d+2*j+1 : ℕ))

def radius (a b : ℚ) (d n : ℕ) : ℚ :=
  b^d * ((b^2)^n / n.factorial * 2) * (b-a)

private theorem exp_error {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (hn : x / (n+1 : ℕ) ≤ 1/2) :
    |Real.exp (-x) - ∑ j ∈ Finset.range n, (-x)^j / j.factorial| ≤ x^n / n.factorial * 2 := by
  have hh : ‖((-x : ℝ) : ℂ)‖ = x := by simp [abs_of_nonneg hx]
  have h := Complex.exp_bound' (x := ((-x : ℝ) : ℂ)) (n := n) (by rwa [hh])
  rw [hh] at h
  norm_cast at h

private theorem center_eq (a b : ℚ) (d n : ℕ) :
    (center a b d n : ℝ) =
    ∫ r in (a : ℝ)..(b : ℝ), r^d * ∑ j ∈ Finset.range n, (-(r^2))^j / j.factorial := by
  let c (j : ℕ) : ℝ := (-1 : ℝ)^j / j.factorial
  have he (r : ℝ) : r^d * ∑ j ∈ Finset.range n, (-(r^2))^j / j.factorial =
      ∑ j ∈ Finset.range n, c j * r^(d+2*j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(r^2) = (-1)*r^2 by ring, mul_pow, ← pow_mul, pow_add]
    dsimp [c]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous
    (fun r : ℝ => c j * r^(d+2*j))).intervalIntegrable _ _)]
  unfold center
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [c]

/-- Every arithmetic input on the right is rational, including the error. -/
theorem moment_enclosure {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (d n : ℕ)
    (hn : 2*b^2 ≤ n+1) :
    |moment a b d - (center a b d n : ℝ)| ≤ (radius a b d n : ℝ) := by
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hn' : 2*(b : ℝ)^2 ≤ (n : ℝ)+1 := by exact_mod_cast hn
  let C := (b : ℝ)^d * (((b : ℝ)^2)^n / n.factorial * 2)
  rw [center_eq, moment, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun r : ℝ => r^d * Real.exp (-(r^2)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun r : ℝ => r^d * ∑ j ∈ Finset.range n,
      (-(r^2))^j / j.factorial)).intervalIntegrable _ _)]
  have he (r : ℝ) (hr : r ∈ Set.uIoc (a : ℝ) b) :
      ‖r^d * Real.exp (-(r^2)) - r^d * ∑ j ∈ Finset.range n, (-(r^2))^j / j.factorial‖ ≤ C := by
    rw [Set.uIoc_of_le hab'] at hr
    have hr0 := ha'.trans hr.1.le
    have hr2 := pow_le_pow_left₀ hr0 hr.2 2
    have hh := exp_error (sq_nonneg r) n (by
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      linarith)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg hr0 d), Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ hr0 hr.2 d) (hh.trans (by gcongr))
      (abs_nonneg _) (pow_nonneg (ha'.trans hab') _)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab')] at hh
  simpa [C,radius] using hh

/-- Coefficient of x^j in twice the signed associated Laguerre polynomial. -/
def weight (u m j : ℕ) : ℚ :=
  2 * (-1 : ℚ)^(u+j) * (u+m).choose (u-j) / j.factorial

noncomputable def amplitude (a b : ℝ) (u m : ℕ) : ℝ :=
  ∫ r in a..b, ∑ j ∈ Finset.range (u+1), (weight u m j : ℝ) *
    (r^(m+2*j+1) * Real.exp (-(r^2)))

def amplitudeCenter (a b : ℚ) (u m n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (u+1), weight u m j * center a b (m+2*j+1) n

def amplitudeRadius (a b : ℚ) (u m n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (u+1), |weight u m j| * radius a b (m+2*j+1) n

/-- An enclosure for the signed Laguerre projection on an entire bin. -/
theorem amplitude_enclosure {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (u m n : ℕ)
    (hn : 2*b^2 ≤ n+1) : |amplitude a b u m - (amplitudeCenter a b u m n : ℝ)| ≤
      (amplitudeRadius a b u m n : ℝ) := by
  rw [amplitude, intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous (fun r : ℝ => (weight u m j : ℝ) *
      (r^(m+2*j+1)*Real.exp (-(r^2))))).intervalIntegrable _ _)]
  simp only [amplitudeCenter, amplitudeRadius, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs,
    intervalIntegral.integral_const_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (moment_enclosure ha hab (m+2*j+1) n hn) (abs_nonneg _)

end Grothendieck.Radial
