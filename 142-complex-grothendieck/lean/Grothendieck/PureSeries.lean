import Grothendieck.PureCoefficients

open Finset Polynomial
open scoped Real Polynomial

namespace Grothendieck.Pure

/-- Scalar phase coefficients, omitting the common factor π. -/
def scalarCoefficient (d : ℕ) : ℚ :=
  if d%2=1 then (centralRatio (d/2))^2/(4*((d/2:ℕ)+1:ℚ)) else 0

private theorem helper_off {a b c d : ℕ} (h : b≠a+1 ∨ c≠0 ∨ d≠0) :
    projectionEnergy (fun p => Cell.unitPhase p.1) a b c d=0 := by
  rw [helper_energy,plainWick_closed]
  rcases h with h|h|h
  · rw [phaseWick_off h]; simp
  · simp [h]
  · simp [h]

private theorem weighted_helper (n : ℕ) :
    (((2*n+1).choose n : ℂ)/(2*n+1).factorial)*
        (projectionEnergy (fun p => Cell.unitPhase p.1) n (n+1) 0 0 : ℂ) =
    (Real.pi : ℂ)*((centralRatio n : ℂ)^2/(4*(n+1))) := by
  rw [helper_energy,phaseWick_closed,plainWick_closed]
  simp only [and_self,ite_true,Int.cast_one,mul_one,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ratCast,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_neg,
    Rat.cast_one,Rat.cast_ofNat]
  have hfac := Nat.choose_mul_factorial_mul_factorial (n:=2*n+1) (k:=n) (by omega)
  rw [show 2*n+1-n=n+1 by omega,Nat.factorial_succ] at hfac
  have hc : ((2*n+1).choose n : ℂ)*n.factorial*((n+1)*(n.factorial:ℂ))=(2*n+1).factorial := by
    exact_mod_cast hfac
  have hs : ((-1:ℂ)^n)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hp : (↑(2*n+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  simp only [mul_pow,div_pow,hs,one_mul]
  field_simp [hp,hn]
  rw [← hc]
  ring

private theorem scalar_mode (d e : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (e+1),
      ((d.choose i : ℂ)/d.factorial * ((e.choose j : ℂ)/e.factorial)) *
        (projectionEnergy (fun p => Cell.unitPhase p.1) i (d-i) j (e-j) : ℂ)) =
    if e=0 then (Real.pi : ℂ)*(scalarCoefficient d:ℂ) else 0 := by
  by_cases he : e=0
  · subst e
    simp only [Nat.zero_add,ite_true,Finset.sum_range_one,Nat.choose_self,Nat.factorial_zero,
      Nat.cast_one,div_one,mul_one,Nat.sub_zero]
    by_cases h : d%2=1
    · let n := d/2
      have hd : d=2*n+1 := by dsimp [n]; omega
      rw [Finset.sum_eq_single_of_mem n (by simp; omega)]
      · rw [hd,show 2*n+1-n=n+1 by omega,weighted_helper]
        simp [scalarCoefficient,show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega]
      · intro i hi hin
        have hx := Finset.mem_range.mp hi
        rw [helper_off (Or.inl (by omega)),Complex.ofReal_zero,mul_zero]
    · rw [show scalarCoefficient d=0 by simp [scalarCoefficient,h],Rat.cast_zero,mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hx := Finset.mem_range.mp hi
      rw [helper_off (Or.inl (by omega)),Complex.ofReal_zero,mul_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [helper_off (Or.inr (by omega)),Complex.ofReal_zero,mul_zero]

theorem helper_taylor (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0) (n : ℕ) :
    taylorCoefficient (fun z => densityKernel (fun p => Cell.unitPhase p.1) (P.eval z) (Q.eval z)) n =
    (Real.pi : ℂ)*∑ d ∈ range (n+1), (P^d).coeff n*(scalarCoefficient d:ℂ) := by
  rw [densityKernel_energy_formula (F := fun p => Cell.unitPhase p.1) (Cell.unitPhase_measurable.comp measurable_fst)
    (fun p => (Cell.unitPhase_norm p.1).le) P Q hp hq n,Finset.mul_sum]
  simp_rw [scalar_mode]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp; ring
  · intro j _ hj
    simp [hj]

end Grothendieck.Pure
