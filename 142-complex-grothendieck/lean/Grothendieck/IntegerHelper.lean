import Grothendieck.RationalHelper
import Grothendieck.ScalarInteger
import Grothendieck.PolynomialPacking

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

theorem helperFactor_abs (cs : Array ℚ) (hc : (Row.helper cs).Valid) (pos : Bool) (n : ℕ) :
    |helperFactor cs pos n|≤1 := by
  let Q := helperReal cs true
  have hd := helperReal_dominates cs
  have hs := Pure.composed_mass Q (fun i => (abs_nonneg _).trans (hd i)) (helperReal_budget cs hc)
  have hn (k : ℕ) : 0≤Pure.composed Q k :=
    (abs_nonneg _).trans (Pure.composed_dominates _ _ hd k)
  have hq : Pure.composed Q n≤1 := (hs.1.le_tsum n (fun i _ => hn i)).trans hs.2
  have h : |Pure.composed (helperReal cs pos) n|≤1 := by
    cases pos
    · exact (Pure.composed_dominates _ _ hd n).trans hq
    · change |Pure.composed Q n|≤1
      rwa [abs_of_nonneg (hn n)]
  rw [composed_factor,abs_mul,abs_of_pos Real.pi_pos] at h
  have hp : (1:ℝ)≤Real.pi := by linarith [Real.pi_gt_three]
  have h' := (le_mul_of_one_le_left (show 0≤(|helperFactor cs pos n|:ℝ) by positivity) hp).trans h
  exact_mod_cast h'

noncomputable def helperIntegerPolynomial (T : ℤ[X]) (den N : ℕ) : ℤ[X] :=
  ∑ d∈range (N+1), C ((Pure.integerScalar d:ℤ)*(4*(den:ℤ))^(N-d))*T^d

private theorem helper_zero (cs : Array ℚ) (pos : Bool) : (helperQ cs pos).coeff 0=0 := by
  simp only [helperQ,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : ¬0=2*i.val+1),mul_zero]

theorem helperInteger_coeff (cs : Array ℚ) (pos : Bool) (T : ℤ[X]) {den N n : ℕ} 
    (ht : T.map (Int.castRingHom ℚ)=C (den:ℚ)*helperQ cs pos) (hn : n≤N) :
    ((helperIntegerPolynomial T den N).coeff n:ℚ)=(4*(den:ℚ))^N*helperFactor cs pos n := by
  let P := helperQ cs pos
  have hx : X ∣ P := X_dvd_iff.mpr (helper_zero ..)
  have term (d : ℕ) (hd : d≤N) :
      (((Pure.integerScalar d:ℤ)*(4*(den:ℤ))^(N-d)*(T^d).coeff n:ℤ):ℚ)=
        (4*(den:ℚ))^N*(Pure.scalarCoefficient d*(P^d).coeff n) := by
    have hh : (((T^d).coeff n:ℤ):ℚ)=(den:ℚ)^d*(P^d).coeff n := by
      change ((Int.castRingHom ℚ) ((T^d).coeff n))=_
      rw [← coeff_map,Polynomial.map_pow,ht,mul_pow,← C_pow,coeff_C_mul]
    push_cast
    have hp : (4*(den:ℚ))^N=(4*(den:ℚ))^(N-d)*(4*(den:ℚ))^d := by
      rw [← pow_add,Nat.sub_add_cancel hd]
    rw [hh,Pure.integerScalar_eq,hp,mul_pow (4:ℚ) _ d]
    ring
  simp only [helperIntegerPolynomial,finsetSum_coeff,coeff_C_mul,Int.cast_sum]
  have he := sum_congr (s₁:=range (N+1)) rfl (fun d hd => term d (by have := mem_range.mp hd; omega))
  rw [he,← mul_sum,helperFactor]
  congr 1
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega : n+1≤N+1))
  · intro d hd
    have hd' := mem_sdiff.mp hd
    have hh : n<d := by have := hd'.2; simp at this; omega
    rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx d) n hh,mul_zero]
  · intro _ _; rfl

end Grothendieck.Harmonic
