module

public import Track175.Angular
public import Track175.BallDerivative

@[expose] public section

/-! Spherical Bessel coefficients as Legendre moments of a phase-shifted
plane wave. All integrals use probability normalization after division by two. -/
noncomputable section
namespace Track175.Bessel
open Real Set Legendre

def integrand (t : ℝ) (l : ℕ) (u : ℝ) := P u l * phase l (t*u)
def moment (t : ℝ) (l : ℕ) := ∫ u in (-1 : ℝ)..1, integrand t l u

theorem integrand_cont (t : ℝ) (l : ℕ) : Continuous (integrand t l) := by
  exact (continuous_P _).mul (show Continuous (fun u => phase l (t*u)) by
    unfold phase; fun_prop)

theorem phase_deriv (t u : ℝ) (l : ℕ) :
    HasDerivAt (fun x => phase (l+1) (t*x)) (t * phase l (t*u)) u := by
  unfold phase
  convert! ((((hasDerivAt_id' u).const_mul t).sub_const
    (((l+1 : ℕ) : ℝ)*π/2))).cos using 1
  push_cast
  rw [show t*u - ((l : ℝ)+1)*π/2 = t*u - l*π/2 - π/2 by ring, sin_sub]
  simp
  ring

theorem moment_step (t : ℝ) (l : ℕ) :
    (2*l+3 : ℝ)*moment t (l+1) = t * (moment t (l+2) + moment t l) := by
  let f := fun u => (P u (l+2)-P u l) * phase (l+1) (t*u)
  have he (u : ℝ) (hu : |u| = 1) : f u = 0 := by
    simp [f, endpoint hu]
  have hd (u : ℝ) (_ : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt f ((2*l+3 : ℝ)*integrand t (l+1) u -
        t*(integrand t (l+2) u + integrand t l u)) u := by
    convert! (((hasDerivAt_P u (l+2)).sub (hasDerivAt_P u l)).mul
      (phase_deriv t u l)) using 1
    simp only [D_step, integrand, phase_two, Pi.sub_apply]
    ring
  have ha : Continuous (fun u => (2*l+3 : ℝ)*integrand t (l+1) u) :=
    continuous_const.mul (integrand_cont _ _)
  have hb : Continuous (fun u => t*(integrand t (l+2) u + integrand t l u)) :=
    continuous_const.mul ((integrand_cont _ _).add (integrand_cont _ _))
  have hc : Continuous (fun u => (2*l+3 : ℝ)*integrand t (l+1) u -
      t*(integrand t (l+2) u + integrand t l u)) := ha.sub hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [he 1 (by norm_num), he (-1) (by norm_num), sub_zero,
    intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((integrand_cont _ _).intervalIntegrable _ _)
      ((integrand_cont _ _).intervalIntegrable _ _)] at h
  exact sub_eq_zero.mp h

theorem moment_zero (t : ℝ) : moment t 0 = 2*sinc t := by
  simpa [moment, integrand, phase, P] using cos_average t (r := 1) one_pos

theorem moment_one (t : ℝ) : t*moment t 1 = moment t 0 - 2*cos t := by
  have hd (u : ℝ) (_ : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun x => x * cos (t*x)) (integrand t 0 u - t * integrand t 1 u) u := by
    convert! (hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_mul t).cos using 1
    simp [integrand, P, phase, cos_sub]
    ring
  have hc : Continuous (fun u => t * integrand t 1 u) := continuous_const.mul (integrand_cont _ _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((integrand_cont _ _).sub hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((integrand_cont _ _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h
  simp only [mul_neg, mul_one, cos_neg, one_mul, neg_mul] at h
  unfold moment
  linarith

theorem projection (t : ℝ) (l : ℕ) : moment t l = 2*j l t := by
  by_cases ht : t = 0
  · subst t
    cases l with
    | zero => exact moment_zero _
    | succ n =>
      simp only [moment, integrand, zero_mul, intervalIntegral.integral_mul_const,
        vanishing_integral, j_at_zero, mul_zero]
  induction l using Nat.twoStepInduction with
  | zero => exact moment_zero _
  | one =>
    apply mul_left_cancel₀ ht
    rw [moment_one, moment_zero, j_succ, z_zero, j_zero]
    push_cast
    field_simp
    ring
  | more n h k =>
    have he := moment_step t n
    rw [h, k] at he
    rw [j_succ, z_succ]
    push_cast
    field_simp
    linarith

end Track175.Bessel
