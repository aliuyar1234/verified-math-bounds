module

public import HerzogSchonheim.WeightedSeries
public import HerzogSchonheim.Coordinates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The factors 3/4 and 5/8 for the two modified comparisons -/

public section
namespace HerzogSchonheim.Exponents
open Finset
variable {n : ℕ}

private theorem first_two (hn : 0 < n) (h : 10 ∣ n) :
    2 ∈ n.primeFactors ∧ 5 ∈ n.primeFactors.erase 2 := by
  exact ⟨Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h) hn.ne',
    mem_erase.mpr ⟨by decide,(by decide : Nat.Prime 5).mem_primeFactors
      (dvd_trans (by decide) h) hn.ne'⟩⟩

theorem theta_scheme (hn : 0 < n) (h : 10 ∣ n) :
    Scheme (theta n) n ∧ base (theta n) = 3/4 * rate n := by
  obtain ⟨h2,h5⟩ := first_two hn h
  have hs : (n.primeFactors.erase 2).erase 5 ⊆ n.primeFactors :=
    (erase_subset _ _).trans (erase_subset _ _)
  constructor
  · refine ⟨List.cons_ne_nil _ _,?_⟩
    intro d hd
    refine ⟨(fit_moved hn hd).1,?_⟩
    rw [prod_inv hn hd,← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h5,theta]
    change (1/2:ℚ) ^ moved false d * ((2/5:ℚ) ^ d.factorization 5 *
      wt (ordinary n ((n.primeFactors.erase 2).erase 5)) d) = _
    rw [wt_plain hs]
    simp only [moved,Bool.false_eq_true,ite_false,add_zero,pow_add]
    push_cast
    rw [mul_assoc,← mul_assoc ((1/2:ℚ) ^ d.factorization 5),← mul_pow]
    norm_num
  rw [rate,← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h5,theta]
  change (1-1/2:ℚ) * ((1-2/5:ℚ) * base (ordinary n ((n.primeFactors.erase 2).erase 5))) = _
  rw [base_plain hs]
  push_cast
  ring

theorem psi_scheme (hn : 0 < n) (h : 70 ∣ n) :
    Scheme (psi n) n ∧ base (psi n) = 5/8 * rate n := by
  obtain ⟨h2,h5⟩ := first_two hn (dvd_trans (by decide) h)
  have h7 : 7 ∈ (n.primeFactors.erase 2).erase 5 := mem_erase.mpr ⟨by decide,
    mem_erase.mpr ⟨by decide,(by decide : Nat.Prime 7).mem_primeFactors
      (dvd_trans (by decide) h) hn.ne'⟩⟩
  have hs : ((n.primeFactors.erase 2).erase 5).erase 7 ⊆ n.primeFactors :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  constructor
  · refine ⟨List.cons_ne_nil _ _,?_⟩
    intro d hd
    refine ⟨(fit_moved hn hd).2,?_⟩
    rw [prod_inv hn hd,← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h5,← mul_prod_erase _ _ h7,psi]
    change (1/2:ℚ) ^ moved true d * ((2/5:ℚ) ^ d.factorization 5 *
      ((2/7:ℚ) ^ d.factorization 7 * wt (ordinary n (((n.primeFactors.erase 2).erase 5).erase 7)) d)) = _
    rw [wt_plain hs]
    simp only [moved,ite_true,pow_add]
    push_cast
    have e5 : (5:ℚ)⁻¹ = 1/2*(2/5) := by norm_num
    have e7 : (7:ℚ)⁻¹ = 1/2*(2/7) := by norm_num
    rw [e5,e7,mul_pow,mul_pow,← one_div (2:ℚ)]
    ring
  rw [rate,← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h5,← mul_prod_erase _ _ h7,psi]
  change (1-1/2:ℚ) * ((1-2/5:ℚ) * ((1-2/7:ℚ) *
    base (ordinary n (((n.primeFactors.erase 2).erase 5).erase 7)))) = _
  rw [base_plain hs]
  push_cast
  ring

end HerzogSchonheim.Exponents
