import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Complex Set Metric Real
open scoped BigOperators ComplexConjugate

namespace Bloch

/-- Taylor coefficient of degree n of the holomorphic function being tested. -/
noncomputable def coefficient (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n g 0 / n.factorial

private theorem average_negative_mode {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (closedBall 0 1)) (n : ℕ) :
    circleAverage (fun z => g z / z^n) 0 1 = coefficient g n := by
  rw [circleAverage_eq_circleIntegral one_ne_zero]
  have hi := hd.circleIntegral_one_div_sub_center_pow_smul zero_lt_one n
  have he : (∮ z in C(0,1), (z - 0)⁻¹ • (g z / z ^ n)) =
      ∮ z in C(0,1), (1 / (z - 0) ^ (n + 1)) • g z := by
    apply circleIntegral.integral_congr zero_le_one
    intro z hz
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, one_mul, pow_succ, mul_inv_rev]
    ring
  rw [he, hi]
  dsimp [coefficient]
  simp only [div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, mul_comm]

/-- Entry indexed by the two powers in a squared trigonometric polynomial. -/
noncomputable def momentEntry (g : ℂ → ℂ) (j k : ℕ) : ℂ :=
  if j ≤ k then coefficient g (k-j) else 0

private theorem conj_of_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : conj z = z⁻¹ := by
  have hh : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
  have hz0 : z ≠ 0 := by intro e; simp [e] at hh
  have ha := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq, hh] at ha
  apply (mul_right_inj' hz0).mp
  simpa [hz0] using ha

theorem circleAverage_mode {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (closedBall 0 1)) (j k : ℕ) :
    circleAverage (fun z => (g z * z^j) * conj z^k) 0 1 = momentEntry g j k := by
  by_cases hj : j ≤ k
  · rw [momentEntry, ite_eq_left hj, ← average_negative_mode hd]
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
    change g z * z^j * conj z^k = g z / z^(k-j)
    have e : k = (k-j) + j := (Nat.sub_add_cancel hj).symm
    rw [conj_of_sphere hz', inv_pow, show z^k = z^(k-j)*z^j by rw [← pow_add, ← e]]
    field_simp
  · have hkj := Nat.lt_of_not_ge hj
    have hmode : circleAverage (fun z => (g z * z^j) * conj z^k) 0 1 =
        circleAverage (fun z => g z * z^(j-k)) 0 1 := by
      apply circleAverage_congr_sphere
      intro z hz
      have hz' : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
      have e : j = (j-k) + k := (Nat.sub_add_cancel hkj.le).symm
      change g z * z^j * conj z^k = g z * z^(j-k)
      rw [conj_of_sphere hz', show z^j = z^(j-k)*z^k by rw [← pow_add, ← e], inv_pow]
      field_simp
    rw [hmode, momentEntry, ite_eq_right hj]
    have hc : DiffContOnCl ℂ (fun z : ℂ => g z * z^(j-k)) (ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact ((hd.mul (differentiableOn_id.pow _)).mono closure_ball_subset_closedBall).diffContOnCl
    rw [hc.circleAverage]
    simp [Nat.sub_ne_zero_of_lt hkj]

/-- Every finite polynomial test of a nonnegative real part gives a
positive semidefinite Toeplitz moment inequality on the Taylor coefficients. -/
theorem moment_positive {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (closedBall 0 1))
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (g z).re) (S : Finset ℕ) (w : ℕ → ℂ) :
    0 ≤ (∑ j ∈ S, ∑ k ∈ S, (w j * conj (w k)) * momentEntry g j k).re := by
  let P (z : ℂ) := ∑ j ∈ S, w j * z^j
  let T (j k : ℕ) (z : ℂ) := (w j * conj (w k)) * ((g z * z^j) * conj z^k)
  have hc : ContinuousOn g (sphere (0 : ℂ) 1) := hd.continuousOn.mono sphere_subset_closedBall
  have hci (j k : ℕ) : CircleIntegrable (T j k) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    dsimp [T]
    fun_prop
  have hsum (z : ℂ) : ∑ j ∈ S, ∑ k ∈ S, T j k z = g z * (P z * conj (P z)) := by
    rw [Finset.sum_comm]
    simp only [P, map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [T]
    ring
  have hrow (j k : ℕ) : circleAverage (T j k) 0 1 = (w j * conj (w k)) * momentEntry g j k := by
    rw [← circleAverage_mode hd]
    exact circleAverage_fun_smul (𝕜 := ℂ) (a := w j * conj (w k)) (f := fun z => (g z * z^j) * conj z^k)
  let F (z : ℂ) := ∑ j ∈ S, ∑ k ∈ S, T j k z
  have hi : CircleIntegrable F 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    dsimp [F, T]
    fun_prop
  have hmean : circleAverage F 0 1 = ∑ j ∈ S, ∑ k ∈ S, (w j * conj (w k)) * momentEntry g j k := by
    simp only [F]
    rw [circleAverage_fun_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [circleAverage_fun_sum (fun k _ => hci j k)]
      simp_rw [hrow]
    · intro j _
      apply ContinuousOn.circleIntegrable zero_le_one
      dsimp [T]
      fun_prop
  rw [← hmean, ← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hi]
  apply circleAverage_nonneg_of_nonneg
  intro z hz
  change 0 ≤ (F z).re
  simp only [F, hsum, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  exact mul_nonneg (hpos _ (by simpa using hz)) (Complex.normSq_nonneg _)

/-- Apply the finite moment test to the normalized logarithm at any radius
and any rotation. This is the disk-to-coefficient constraint used by both banks. -/
theorem logarithmic_moment_row {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1-‖z‖^2))
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (S : Finset ℕ) (w : ℕ → ℂ) :
    0 ≤ (∑ j ∈ S, ∑ k ∈ S, (w j * conj (w k)) *
      momentEntry (fun z => ((-Real.log (1-s^2) : ℝ) : ℂ) - g ((s : ℂ)*ξ*z)) j k).re := by
  have sm : MapsTo (fun z : ℂ => (s : ℂ)*ξ*z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_mul, hξ, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_right hs (mem_closedBall_zero_iff.mp hz)).trans_lt hs1
  apply moment_positive (DifferentiableOn.const_sub (hd.comp (by fun_prop) sm) _)
  intro z hz
  have h := hb _ (sm (sphere_subset_closedBall hz))
  have hz1 : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hξ, hz1, mul_one] at h
  exact sub_nonneg.mpr h

end Bloch
