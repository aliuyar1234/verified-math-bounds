import Grothendieck.SparseHelperCode
import Grothendieck.HarmonicWitness

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

def helperDen (cs : Array ℚ) : ℕ := cs.foldl (fun d c => Nat.lcm d c.den) 1

def Row.integralHelper : Row → Prop
  | .angular .. => True
  | .helper cs => 0<helperDen cs ∧ ∀ j : Fin cs.size,
      ((((helperDen cs:ℚ)*cs[j.val]).num:ℚ))=(helperDen cs:ℚ)*cs[j.val]

instance (r : Row) : Decidable r.integralHelper := by cases r <;> unfold Row.integralHelper <;> infer_instance

theorem integralHelper_rows (i : Fin 17) : (rows i).integralHelper := by
  fin_cases i <;> decide +kernel

def helperTerms (cs : Array ℚ) (pos : Bool) : List (ℕ×ℤ) :=
  List.ofFn fun j : Fin cs.size =>
    let z := ((helperDen cs:ℚ)*cs[j.val]).num
    (2*j.val+1,if pos then |z| else z)

private theorem sparse_list (xs : List (ℕ×ℤ)) :
    sparsePolynomial xs=(xs.map fun t => C t.2*X^t.1).sum := by
  induction xs with
  | nil => rfl
  | cons head tail ih => obtain ⟨i,z⟩ := head; simp [sparsePolynomial,ih]

theorem helperTerms_map (cs : Array ℚ) (pos : Bool) (hc : (Row.helper cs).integralHelper) :
    (sparsePolynomial (helperTerms cs pos)).map (Int.castRingHom ℚ)=C (helperDen cs:ℚ)*helperQ cs pos := by
  rw [sparse_list,helperTerms,List.map_ofFn,List.sum_ofFn,Polynomial.map_sum,helperQ,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← mul_assoc,← C_mul]
  congr 2
  obtain ⟨_,he⟩ := hc
  cases pos
  · exact he j
  · simpa only [ite_true,Int.coe_castRingHom,Int.cast_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (helperDen cs) : (0:ℚ)≤helperDen cs)] using congrArg abs (he j)

end Grothendieck.Harmonic
