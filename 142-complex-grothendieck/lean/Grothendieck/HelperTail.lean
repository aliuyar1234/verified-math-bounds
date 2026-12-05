import Grothendieck.PureTail
import Grothendieck.LeadingFormula

open Polynomial Finset
open scoped Polynomial Real

namespace Grothendieck.Harmonic

noncomputable def helperReal (cs : Array ℚ) (positive : Bool) : ℝ[X] :=
  ∑ j : Fin cs.size, C (if positive then |(cs[j.val]:ℝ)| else (cs[j.val]:ℝ))*X^(2*j.val+1)

theorem helperReal_dominates (cs : Array ℚ) (n : ℕ) :
    |(helperReal cs false).coeff n|≤(helperReal cs true).coeff n := by
  simp only [helperReal,Bool.false_eq_true,↓reduceIte,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

theorem helperReal_budget (cs : Array ℚ) (hc : (Row.helper cs).Valid) :
    (helperReal cs true).eval 1≤1 := by
  simp only [helperReal,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,ite_true]
  change ∑ j : Fin cs.size, |cs[j.val]|≤1 at hc
  exact_mod_cast hc

theorem helper_coefficients (cs : Array ℚ) (n : ℕ) : taylorCoefficient (Row.helper cs).continuation n =
    (Pure.composed (helperReal cs false) n:ℂ) := by
  let P := helperPolynomial cs
  have hp : P.eval 0=0 := by simp [P,helperPolynomial,Polynomial.eval_finsetSum]
  have he : (Row.helper cs).continuation = fun z => densityKernel (fun p => Cell.unitPhase p.1) (P.eval z) (X.eval z) := by
    funext z
    simp [Row.continuation,Witness.Row.continuation,P,helperPolynomial,Witness.polyCov,eval_finsetSum]
  have hm : (helperReal cs false).map Complex.ofRealHom=P := by
    simp [helperReal,P,helperPolynomial,Polynomial.map_sum]
  have hpow (d : ℕ) : (P^d).coeff n=(((helperReal cs false)^d).coeff n:ℂ) := by
    rw [← hm,← Polynomial.map_pow,Polynomial.coeff_map]; rfl
  rw [he,Pure.helper_taylor P X hp (by simp),Finset.mul_sum]
  simp only [Pure.composed,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast]
  apply Finset.sum_congr rfl
  intro d _
  rw [hpow]; ring

theorem helper_odd_tail (cs : Array ℚ) (hc : (Row.helper cs).Valid) (N : ℕ) :
    (∑' k : ℕ, ‖taylorCoefficient (Row.helper cs).continuation (2*(k+N)+1)‖) ≤
    1-∑ k∈range N, Pure.composed (helperReal cs true) (2*k+1) := by
  simp only [helper_coefficients,Complex.norm_real,Real.norm_eq_abs]
  exact Pure.composed_odd_tail _ _ (helperReal_dominates cs) (helperReal_budget cs hc) _

theorem helper_odd_summable (cs : Array ℚ) (hc : (Row.helper cs).Valid) (N : ℕ) :
    Summable (fun k : ℕ => ‖taylorCoefficient (Row.helper cs).continuation (2*(k+N)+1)‖) := by
  let Q := helperReal cs true
  let P := helperReal cs false
  have hd := helperReal_dominates cs
  have hs := (Pure.composed_mass Q (fun i => (abs_nonneg _).trans (hd i)) (helperReal_budget cs hc)).1
  have hj : Function.Injective (fun k : ℕ => 2*(k+N)+1) := by intro a b h; change 2*(a+N)+1=2*(b+N)+1 at h; omega
  simp only [helper_coefficients,Complex.norm_real,Real.norm_eq_abs]
  exact (hs.comp_injective hj).of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => Pure.composed_dominates P Q hd _)

end Grothendieck.Harmonic
