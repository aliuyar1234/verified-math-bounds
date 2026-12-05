import Grothendieck.KernelAnalytic
import Grothendieck.OddTaylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial Filter MeasureTheory
open scoped Topology Polynomial

namespace Grothendieck

theorem taylor_product {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoefficient (f*g) n = ∑ i ∈ Finset.range (n+1), taylorCoefficient f i *
      taylorCoefficient g (n-i) := by
  simp only [taylorCoefficient, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

theorem taylor_eval (P : ℂ[X]) (n : ℕ) : taylorCoefficient P.eval n = P.coeff n := by
  have he (k : ℕ) : iteratedDeriv k P.eval = (derivative^[k] P).eval := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext x
      exact Polynomial.deriv _
  rw [taylorCoefficient, he]
  change (n.factorial : ℂ)⁻¹ * ((derivative^[n] P).eval 0) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self,nsmul_eq_mul,Nat.factorial_ne_zero]

private theorem taylor_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoefficient (deriv f) n = (n+1 : ℂ)*taylorCoefficient f (n+1) := by
  simp only [taylorCoefficient, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp [Nat.factorial_ne_zero]

/-- Coefficient recursion for a function satisfying D f' = N f near zero.
The constant coefficient of D is one. -/
theorem taylorCoefficient_ode {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (D N : ℂ[X])
    (hD : D.coeff 0 = 1) (he : D.eval * deriv f =ᶠ[𝓝 0] N.eval * f) (n : ℕ) :
    (n+1 : ℂ)*taylorCoefficient f (n+1) =
      (∑ i ∈ Finset.range (n+1), N.coeff i*taylorCoefficient f (n-i)) -
      ∑ j ∈ Finset.range n, D.coeff (j+1) *
        ((n-(j+1) : ℕ)+1 : ℂ)*taylorCoefficient f (n-(j+1)+1) := by
  have eqn : taylorCoefficient (D.eval * deriv f) n = taylorCoefficient (N.eval * f) n :=
    congrArg (_ * ·) (he.iteratedDeriv_eq n)
  have ha (P : ℂ[X]) : AnalyticAt ℂ P.eval 0 := (show Differentiable ℂ P.eval from fun z => (P.hasDerivAt z).differentiableAt).analyticAt 0
  rw [taylor_product (ha D) hf.deriv, taylor_product (ha N) hf] at eqn
  simp only [taylor_eval,taylor_deriv] at eqn
  rw [Finset.sum_range_succ'] at eqn
  simp only [hD, Nat.sub_zero, one_mul] at eqn
  simp only [mul_assoc]
  linear_combination eqn

/-- Polynomial denominator after differentiating one Gaussian density. -/
noncomputable def gaussianDen (P : ℂ[X]) : ℂ[X] := (1-P^2)^2

/-- Polynomial numerator of the logarithmic derivative, after substituting P. -/
noncomputable def gaussianNum (P : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  P.derivative * (2*P*(1-P^2) + C a*(1-P)^2 - C b*(1+P)^2)

private theorem density_ode (P : ℂ[X]) (p : GaussianDiagonal) (t : ℂ)
    (hp : P.eval t ≠ 1) (hm : P.eval t ≠ -1) :
    (gaussianDen P).eval t * deriv (fun z => diagonalDensity (P.eval z) p) t =
    (gaussianNum P (planarSq p.1) (planarSq p.2)).eval t * diagonalDensity (P.eval t) p := by
  let a : ℂ := planarSq p.1
  let b : ℂ := planarSq p.2
  have hp' : 1-P.eval t ≠ 0 := sub_ne_zero.mpr hp.symm
  have hm' : 1+P.eval t ≠ 0 := by intro h; apply hm; linear_combination h
  have hsq : 1-(P.eval t)^2 ≠ 0 := by
    rw [show 1-(P.eval t)^2=(1-P.eval t)*(1+P.eval t) by ring]
    exact mul_ne_zero hp' hm'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := P.hasDerivAt t
  have hd1 := (hasDerivAt_const t (1 : ℂ)).sub (hd.pow 2)
  have hpre := (hd1.const_mul ((Real.pi : ℂ)^2)).inv (mul_ne_zero (pow_ne_zero _ hpi) hsq)
  have hplus := ((hasDerivAt_const t (1 : ℂ)).add hd).inv hm'
  have hminus := ((hasDerivAt_const t (1 : ℂ)).sub hd).inv hp'
  have hex := ((hplus.neg.mul_const a).sub (hminus.mul_const b)).cexp
  simp only [diagonalDensity_exp]
  have hh := (hpre.mul hex).deriv
  simp only [Pi.mul_def,Pi.inv_def,Pi.pow_def,Pi.add_def,Pi.sub_def,Pi.neg_def,a,b] at hh
  rw [hh]
  simp [gaussianDen, gaussianNum]
  field_simp [hpi,hsq,hp',hm']
  ring

/-- Coefficients of the solution of D f' = N f with initial value one. -/
noncomputable def odeCoefficient (D N : ℂ[X]) : ℕ → ℂ
  | 0 => 1
  | n+1 => (∑ j ∈ Finset.range (n+1),
      (N.coeff j-(n-j : ℕ)*D.coeff (j+1))*odeCoefficient D N (n-j)) / (n+1)
termination_by n => n
decreasing_by omega

private theorem taylor_from_ode {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (D N : ℂ[X])
    (hD : D.coeff 0 = 1) (he : D.eval * deriv f =ᶠ[𝓝 0] N.eval * f) (n : ℕ) :
    taylorCoefficient f n = f 0 * odeCoefficient D N n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [taylorCoefficient,odeCoefficient]
    | succ n =>
      have hh := taylorCoefficient_ode hf D N hD he n
      have hsum : (∑ j ∈ Finset.range n, D.coeff (j+1) * ((n-(j+1):ℕ)+1 : ℂ) *
          taylorCoefficient f (n-(j+1)+1)) =
          ∑ j ∈ Finset.range (n+1), (n-j : ℕ)*D.coeff (j+1)*taylorCoefficient f (n-j) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hji := Finset.mem_range.mp hj
        have hi : n-(j+1)+1=n-j := by omega
        rw [← Nat.cast_add_one, hi, mul_comm (D.coeff _)]
      rw [hsum,← Finset.sum_sub_distrib] at hh
      rw [odeCoefficient, ← mul_div_assoc, eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n),
        mul_comm _ (↑n+1 : ℂ), hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega)]
      ring

noncomputable def jointDen (P Q : ℂ[X]) : ℂ[X] := gaussianDen P * gaussianDen Q

noncomputable def jointNum (P Q : ℂ[X]) (p : GaussianDiagonal × GaussianDiagonal) : ℂ[X] :=
  gaussianNum P (planarSq p.1.1) (planarSq p.1.2) * gaussianDen Q +
  gaussianNum Q (planarSq p.2.1) (planarSq p.2.2) * gaussianDen P

private theorem joint_taylor (P Q : ℂ[X]) (hp : P.eval 0 = 0) (hq : Q.eval 0 = 0)
    (p : GaussianDiagonal × GaussianDiagonal) (n : ℕ) :
    taylorCoefficient (fun z => diagonalDensity (P.eval z) p.1 * diagonalDensity (Q.eval z) p.2) n =
      diagonalDensity 0 p.1 * diagonalDensity 0 p.2 * odeCoefficient (jointDen P Q) (jointNum P Q p) n := by
  let f (z : ℂ) := diagonalDensity (P.eval z) p.1
  let g (z : ℂ) := diagonalDensity (Q.eval z) p.2
  have ht (T : ℂ[X]) : AnalyticAt ℂ T.eval 0 :=
    (show Differentiable ℂ T.eval from fun z => (T.hasDerivAt z).differentiableAt).analyticAt _
  have analytic (T : ℂ[X]) (hT : T.eval 0=0) (s : GaussianDiagonal) :
      AnalyticAt ℂ (fun z => diagonalDensity (T.eval z) s) 0 := by
    have := ht T
    simp only [diagonalDensity_exp]
    fun_prop (disch := simp [hT,Real.pi_ne_zero])
  have hf := analytic P hp p.1
  have hg := analytic Q hq p.2
  have hn : (jointDen P Q).coeff 0=1 := by rw [coeff_zero_eq_eval_zero]; simp [jointDen,gaussianDen,hp,hq]
  have ok (T : ℂ[X]) (hT : T.eval 0=0) : ∀ᶠ z in 𝓝 0, T.eval z ≠ 1 ∧ T.eval z ≠ -1 := by
    exact ((ht T).continuousAt.eventually_ne (by simp [hT])).and
      ((ht T).continuousAt.eventually_ne (by simp [hT]))
  have hode : (jointDen P Q).eval * deriv (f*g) =ᶠ[𝓝 0] (jointNum P Q p).eval * (f*g) := by
    filter_upwards [ok P hp,ok Q hq,hf.eventually_analyticAt,hg.eventually_analyticAt]
      with z hP hQ hF hG
    have he := density_ode P p.1 z hP.1 hP.2
    have he' := density_ode Q p.2 z hQ.1 hQ.2
    change (gaussianDen P).eval z * deriv f z = _ at he
    change (gaussianDen Q).eval z * deriv g z = _ at he'
    change (jointDen P Q).eval z * deriv (f*g) z = (jointNum P Q p).eval z*(f z*g z)
    rw [deriv_mul hF.differentiableAt hG.differentiableAt]
    simp only [jointDen,jointNum,eval_mul,eval_add]
    change _ = (_ * _ + _ * _) * (f z*g z)
    linear_combination (gaussianDen Q).eval z * g z * he + (gaussianDen P).eval z * f z * he'
  have h := taylor_from_ode (f := f*g) (hf.mul hg) _ _ hn hode n
  simpa only [Pi.mul_def,f,g,hp,hq] using h

/-- At every order the Taylor coefficient of the physical density integral is a
finite recurrence against the independent Gaussian density at correlation zero. -/
theorem densityKernel_coefficient_integral {F : ℂ × ℂ → ℂ} (hF : Measurable F)
    (h1 : ∀ p, ‖F p‖ ≤ 1) (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0) (n : ℕ) :
    taylorCoefficient (fun z => densityKernel F (P.eval z) (Q.eval z)) n =
      ∫ p : GaussianDiagonal × GaussianDiagonal, diagonalResponse F p *
        (diagonalDensity 0 p.1 * diagonalDensity 0 p.2 * odeCoefficient (jointDen P Q) (jointNum P Q p) n) := by
  rw [densityKernel_taylorCoefficient hF h1 (fun z => (P.hasDerivAt z).differentiableAt)
    (fun z => (Q.hasDerivAt z).differentiableAt) (by simp [hp]) (by simp [hq]) n]
  simp_rw [joint_taylor P Q hp hq]

end Grothendieck
