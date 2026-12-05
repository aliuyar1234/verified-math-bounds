import Grothendieck.HelperTail

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

noncomputable def helperQ (cs : Array ℚ) (positive : Bool) : ℚ[X] :=
  ∑ j : Fin cs.size, C (if positive then |cs[j.val]| else cs[j.val])*X^(2*j.val+1)

noncomputable def helperFactor (cs : Array ℚ) (positive : Bool) (n : ℕ) : ℚ :=
  ∑ d∈range (n+1), Pure.scalarCoefficient d*((helperQ cs positive)^d).coeff n

private theorem helperQ_map (cs : Array ℚ) (pos : Bool) :
    (helperQ cs pos).map (Rat.castHom ℝ)=helperReal cs pos := by
  cases pos <;> simp only [helperQ,helperReal,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_X,Polynomial.map_pow,
    Bool.false_eq_true,↓reduceIte,Rat.coe_castHom,Rat.cast_abs]

theorem composed_factor (cs : Array ℚ) (pos : Bool) (n : ℕ) :
    Pure.composed (helperReal cs pos) n=Real.pi*(helperFactor cs pos n:ℝ) := by
  simp only [Pure.composed,helperFactor,Rat.cast_sum,Rat.cast_mul,mul_sum,← helperQ_map,
    ← Polynomial.map_pow,coeff_map,Rat.coe_castHom,mul_assoc]

theorem helper_factor (cs : Array ℚ) (n : ℕ) : taylorCoefficient (Row.helper cs).continuation n =
    (Real.pi*(helperFactor cs false n:ℝ):ℝ) := by
  rw [helper_coefficients,composed_factor]

end Grothendieck.Harmonic
