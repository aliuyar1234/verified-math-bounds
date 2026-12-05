import Grothendieck.IntegerHelper

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

theorem packedHelper_factor (cs : Array ℚ) (hc : (Row.helper cs).Valid) (pos : Bool) (T : ℤ[X]) {den N : ℕ}
    (hd : 0<den) (ht : T.map (Int.castRingHom ℚ)=C (den:ℚ)*helperQ cs pos)
    (B D : ℤ) (hD : (4*(den:ℤ))^N<D) (hB : B=2*D) (n : Fin (N+1)) :
    let P := helperIntegerPolynomial T den N
    let word := (P.eval B+offset B D (N+1))%B^(N+1)
    (getDigit B D word n.val:ℚ)/(4*(den:ℚ))^N=helperFactor cs pos n.val := by
  intro P word
  have K : 0<(4*(den:ℤ))^N := by positivity
  have radixPos : 0<B := by omega
  have bound (j : ℕ) (hj : j<N+1) : 0≤P.coeff j+D ∧ P.coeff j+D<B := by
    have hh := helperInteger_coeff cs pos T ht (by omega : j≤N)
    have hpos : (0:ℚ)≤(4*(den:ℚ))^N := by positivity
    have hq : |((P.coeff j:ℤ):ℚ)|≤(4*(den:ℚ))^N := by
      change |((helperIntegerPolynomial T den N).coeff j:ℚ)|≤_
      rw [hh,abs_mul,abs_of_nonneg hpos]
      exact mul_le_of_le_one_right hpos (helperFactor_abs cs hc pos j)
    have hi : |P.coeff j|≤(4*(den:ℤ))^N := by exact_mod_cast hq
    rw [abs_le] at hi
    omega
  rw [show getDigit B D word n.val=P.coeff n.val from packedPolynomial_digit B D radixPos P (N+1) bound n]
  change ((helperIntegerPolynomial T den N).coeff n.val:ℚ)/_=_
  rw [helperInteger_coeff _ _ _ ht (by have := n.isLt; omega)]
  have hn : (4*(den:ℚ))^N≠0 := by positivity
  field_simp

end Grothendieck.Harmonic
