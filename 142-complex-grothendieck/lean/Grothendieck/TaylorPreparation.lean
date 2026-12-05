import Grothendieck.DensityRecurrence
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.Polynomial.Div

open Polynomial Filter
open scoped Polynomial Topology

namespace Grothendieck

/-- Truncate the outer Taylor series and substitute the input polynomial. -/
noncomputable def prepare (c : ℕ → ℂ) (P : ℂ[X]) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), C (c j)*P^j

private theorem analytic_eval (P : ℂ[X]) (x : ℂ) : AnalyticAt ℂ P.eval x :=
  (show Differentiable ℂ P.eval from fun z => (P.hasDerivAt z).differentiableAt).analyticAt _

/-- Truncating before substitution computes every coefficient through the cutoff
because the substituted polynomial vanishes at zero. -/
theorem taylor_prepare {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : ℂ[X])
    (hp : P.eval 0=0) (n k : ℕ) (hk : k ≤ n) :
    taylorCoefficient (fun z => f (P.eval z)) k = (prepare (taylorCoefficient f) P n).coeff k := by
  obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr (P.coeff_zero_eq_eval_zero.trans hp)
  obtain ⟨G,hG,hg⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (n+1)
  let A := prepare (taylorCoefficient f) P n
  let B (z : ℂ) := (Q.eval z)^(n+1) * G (P.eval z)
  have he : (fun z => f (P.eval z)) =ᶠ[𝓝 0] fun z => A.eval z + z^(n+1)*B z := by
    have hc : Filter.Tendsto P.eval (𝓝 0) (𝓝 0) := by simpa [hp] using (analytic_eval P 0).continuousAt.tendsto
    filter_upwards [hc.eventually hg] with z hz
    rw [hz]
    apply congrArg₂ (·+·)
    · simp only [A,prepare,eval_finsetSum,eval_mul,eval_C,eval_pow,smul_eq_mul,taylorCoefficient]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [B,hQ,mul_pow,mul_assoc]
  have hB : AnalyticAt ℂ B 0 := ((analytic_eval Q 0).pow _).mul
    ((show AnalyticAt ℂ G (P.eval 0) by simpa [hp] using hG).comp (f := fun z : ℂ => P.eval z) (analytic_eval P 0))
  have hr : taylorCoefficient (fun z : ℂ => z^(n+1)*B z) k = 0 := by
    change taylorCoefficient ((fun z : ℂ => z^(n+1))*B) k = 0
    rw [taylor_product (by fun_prop) hB]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ n+1 := by have := Finset.mem_range.mp hi; omega
    simp only [taylorCoefficient,iteratedDeriv_fun_pow_zero,ite_eq_right hn,Nat.cast_zero,mul_zero,zero_mul]
  rw [← taylor_eval A]
  unfold taylorCoefficient at hr ⊢
  rw [he.iteratedDeriv_eq k,iteratedDeriv_fun_add (analytic_eval A 0).contDiffAt
    (show AnalyticAt ℂ (fun z : ℂ => z^(n+1)*B z) 0 by fun_prop).contDiffAt,mul_add,hr,add_zero]

/-- The order-n coefficient of the product needs only n+1 coefficients from
each of the two univariate factors. -/
theorem taylor_prepared_product {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0) (n : ℕ) :
    taylorCoefficient (fun z => f (P.eval z)*g (Q.eval z)) n =
      (prepare (taylorCoefficient f) P n * prepare (taylorCoefficient g) Q n).coeff n := by
  let A := prepare (taylorCoefficient f) P n
  let B := prepare (taylorCoefficient g) Q n
  have ha : AnalyticAt ℂ (fun z => f (P.eval z)) 0 :=
    (show AnalyticAt ℂ f (P.eval 0) by simpa [hp] using hf).comp
      (f := fun x : ℂ => P.eval x) (analytic_eval P 0)
  have hb : AnalyticAt ℂ (fun z => g (Q.eval z)) 0 :=
    (show AnalyticAt ℂ g (Q.eval 0) by simpa [hq] using hg).comp
      (f := fun x : ℂ => Q.eval x) (analytic_eval Q 0)
  rw [← taylor_eval (A*B)]
  change taylorCoefficient ((fun z => f (P.eval z))*(fun z => g (Q.eval z))) n =
    taylorCoefficient (fun z => (A*B).eval z) n
  simp only [eval_mul]
  change _ = taylorCoefficient (A.eval*B.eval) n
  rw [taylor_product ha hb,taylor_product (analytic_eval A 0) (analytic_eval B 0)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [taylor_prepare hf P hp n i (by have := Finset.mem_range.mp hi; omega),
    taylor_prepare hg Q hq n (n-i) (Nat.sub_le _ _), taylor_eval,taylor_eval]

end Grothendieck
