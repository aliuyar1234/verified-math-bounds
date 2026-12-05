import Grothendieck.Witness
import Grothendieck.OddTaylor

namespace Grothendieck.Witness

/-- This slight contraction keeps the closed unit disk inside the common disk of analyticity. -/
def contraction : ℚ := 999999/1000000

noncomputable def contractedCoefficient (k : ℕ) : ℂ :=
  taylorCoefficient sixRowContinuation (2*k+1)*(contraction : ℂ)^(2*k+1)

private theorem contraction_lt : ‖(contraction : ℂ)‖ < 1 := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  norm_num [contraction]

theorem contractedCoefficient_summable : Summable (fun k => ‖contractedCoefficient k‖) :=
  (oddTaylor_hasSum sixRowContinuation_analytic.differentiableOn contraction_lt).summable.norm

private theorem kernel_neg (z : ℂ) : sixRowKernel (-z) = -sixRowKernel z := by
  simpa using sixRowKernel_charge (-1) z

theorem contractedCoefficient_radial (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    HasSum (fun k => contractedCoefficient k*(r : ℂ)^(2*k+1))
      (sixRowKernel ((contraction : ℂ)*r)) := by
  have hn : ‖(contraction : ℂ)*(r : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr').trans_lt contraction_lt
  have hs := oddTaylor_hasSum sixRowContinuation_analytic.differentiableOn hn
  have ht : |(contraction : ℝ)*r| < 1 := by
    simpa only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using hn
  have hh (t : ℝ) (ht' : |t| < 1) := (sixRowContinuation_real t ht').symm
  have hp := hh ((contraction : ℝ)*r) ht
  have hm := hh (-((contraction : ℝ)*r)) (by simpa using ht)
  push_cast at hp hm
  rw [hp,hm,kernel_neg] at hs
  convert! hs using 1
  · funext k
    simp [contractedCoefficient, mul_pow, mul_assoc]
  · ring

private noncomputable def alignment : ℂ := star (Cell.unitPhase (contractedCoefficient 0))

private theorem alignment_norm : ‖alignment‖ = 1 := by simp [alignment, Cell.unitPhase_norm]

private theorem alignment_lead : alignment*contractedCoefficient 0 = (‖contractedCoefficient 0‖ : ℂ) := by
  let w := contractedCoefficient 0
  change star (Cell.unitPhase w)*w = (‖w‖ : ℂ)
  by_cases hw : w = 0
  · simp [hw]
  rw [Cell.unitPhase, ite_eq_right hw, phase, star_div₀]
  change ((starRingEnd ℂ) w/(starRingEnd ℂ) (‖w‖ : ℂ))*w = _
  rw [Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
  field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hw]

private noncomputable def alignedKernel (z : ℂ) : ℂ := alignment*sixRowKernel ((contraction : ℂ)*z)

private theorem alignedKernel_valid : RoundingKernel alignedKernel := by
  intro m n M X hX S hS
  have hbudget : ∑ _ : Fin 1, |(contraction : ℝ)| ≤ 1 := by norm_num [contraction]
  have hg : Gram (fun i j => (contraction : ℂ)*X i j) := by
    simpa [grade] using hX.polynomial (fun _ : Fin 1 => (contraction : ℝ)) hbudget
  have he : objective M (fun i j => alignedKernel (X i j)) =
      alignment * objective M (fun i j => sixRowKernel ((contraction : ℂ)*X i j)) := by
    simp [alignedKernel, objective, Finset.mul_sum, mul_left_comm]
  rw [he,norm_mul,alignment_norm,one_mul]
  exact sixRowKernel_valid M _ hg S hS

private theorem alignedKernel_charge (a : Circle) (z : ℂ) :
    alignedKernel (a*z) = a*alignedKernel z := by
  unfold alignedKernel
  rw [mul_left_comm (contraction : ℂ), sixRowKernel_charge, mul_left_comm]

noncomputable def contractedGain : ℝ :=
  ‖contractedCoefficient 0‖ - ∑' k : ℕ, ‖contractedCoefficient (k+1)‖

/-- The remaining estimate is a single lower bound on the gain of specified Taylor
coefficients. The complex-disk expansion and its absolute convergence are proved here. -/
theorem comparison_of_contracted_gain (hpay : 1 ≤ (candidate : ℝ)*contractedGain) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := by
  let c k := alignment*contractedCoefficient (k+1)
  have hc : HasSum (fun k => ‖c k‖) (∑' k : ℕ, ‖contractedCoefficient (k+1)‖) := by
    simpa only [c,norm_mul,alignment_norm,one_mul] using
      ((summable_nat_add_iff (f := fun k => ‖contractedCoefficient k‖) 1).2 contractedCoefficient_summable).hasSum
  have hs (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      HasSum (fun k : ℕ => c k*(r : ℂ)^(2*k+3))
        (alignedKernel r - (‖contractedCoefficient 0‖ : ℂ)*r) := by
    have hh := ((hasSum_nat_add_iff' 1).mpr (contractedCoefficient_radial r hr hr')).mul_left alignment
    simp only [Finset.sum_range_one, Nat.mul_zero, zero_add, pow_one, mul_sub, ← mul_assoc,
      alignment_lead, Nat.mul_add, Nat.mul_one] at hh
    exact hh
  obtain ⟨hb,hk,hg⟩ := comparison_of_kernel alignedKernel_valid hc hpay
    (disk_series_of_radial alignedKernel_charge hs)
  exact ⟨hb,hk,hk.trans_lt hg⟩

end Grothendieck.Witness
