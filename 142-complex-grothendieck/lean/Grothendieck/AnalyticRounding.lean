import Grothendieck.Witness
import Grothendieck.OddTaylor

namespace Grothendieck

structure AnalyticRounding where
  kernel : ℂ → ℂ
  continuation : ℂ → ℂ
  valid : RoundingKernel kernel
  charge (a : Circle) (z : ℂ) : kernel (a*z)=a*kernel z
  analytic : AnalyticOnNhd ℂ continuation (Metric.ball 0 1)
  real_eq (t : ℝ) (ht : |t|<1) : kernel (t:ℂ)=continuation (t:ℂ)

namespace AnalyticRounding

def contraction : ℚ := 999999/1000000

variable (w : AnalyticRounding)

noncomputable def contractedCoefficient (k : ℕ) : ℂ :=
  taylorCoefficient w.continuation (2*k+1)*(contraction : ℂ)^(2*k+1)

theorem contraction_lt : ‖(contraction : ℂ)‖ < 1 := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  norm_num [contraction]

theorem contractedCoefficient_summable : Summable (fun k => ‖w.contractedCoefficient k‖) :=
  (oddTaylor_hasSum w.analytic.differentiableOn contraction_lt).summable.norm

private theorem kernel_neg (z : ℂ) : w.kernel (-z) = -w.kernel z := by
  simpa using w.charge (-1) z

theorem contractedCoefficient_radial (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    HasSum (fun k => w.contractedCoefficient k*(r : ℂ)^(2*k+1))
      (w.kernel ((contraction : ℂ)*r)) := by
  have hn : ‖(contraction : ℂ)*(r : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr').trans_lt contraction_lt
  have hs := oddTaylor_hasSum w.analytic.differentiableOn hn
  have ht : |(contraction : ℝ)*r| < 1 := by
    simpa only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using hn
  have hh (t : ℝ) (ht' : |t| < 1) := (w.real_eq t ht').symm
  have hp := hh ((contraction : ℝ)*r) ht
  have hm := hh (-((contraction : ℝ)*r)) (by simpa using ht)
  push_cast at hp hm
  rw [hp,hm,w.kernel_neg] at hs
  convert! hs using 1
  · funext k
    simp [contractedCoefficient, mul_pow, mul_assoc]
  · ring

private noncomputable def alignment : ℂ := star (Cell.unitPhase (w.contractedCoefficient 0))

private theorem alignment_norm : ‖w.alignment‖ = 1 := by simp [alignment, Cell.unitPhase_norm]

private theorem alignment_lead : w.alignment*w.contractedCoefficient 0 = (‖w.contractedCoefficient 0‖ : ℂ) := by
  let z := w.contractedCoefficient 0
  change star (Cell.unitPhase z)*z = (‖z‖ : ℂ)
  by_cases hw : z = 0
  · simp [hw]
  rw [Cell.unitPhase, ite_eq_right hw, phase, star_div₀]
  change ((starRingEnd ℂ) z/(starRingEnd ℂ) (‖z‖ : ℂ))*z = _
  rw [Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
  field_simp [show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hw]

private noncomputable def alignedKernel (z : ℂ) : ℂ := w.alignment*w.kernel ((contraction : ℂ)*z)

private theorem alignedKernel_valid : RoundingKernel w.alignedKernel := by
  intro m n M X hX S hS
  have hbudget : ∑ _ : Fin 1, |(contraction : ℝ)| ≤ 1 := by norm_num [contraction]
  have hg : Gram (fun i j => (contraction : ℂ)*X i j) := by
    simpa [grade] using hX.polynomial (fun _ : Fin 1 => (contraction : ℝ)) hbudget
  have he : objective M (fun i j => w.alignedKernel (X i j)) =
      w.alignment * objective M (fun i j => w.kernel ((contraction : ℂ)*X i j)) := by
    simp [alignedKernel, objective, Finset.mul_sum, mul_left_comm]
  rw [he,norm_mul,w.alignment_norm,one_mul]
  exact w.valid M _ hg S hS

private theorem alignedKernel_charge (a : Circle) (z : ℂ) :
    w.alignedKernel (a*z) = a*w.alignedKernel z := by
  unfold alignedKernel
  rw [mul_left_comm (contraction : ℂ), w.charge, mul_left_comm]

noncomputable def contractedGain : ℝ :=
  ‖w.contractedCoefficient 0‖ - ∑' k : ℕ, ‖w.contractedCoefficient (k+1)‖

/-- The remaining estimate is a single lower bound on the gain of specified Taylor
coefficients. The complex-disk expansion and its absolute convergence are proved here. -/
theorem comparison_of_contracted_gain (hpay : 1 ≤ (candidate : ℝ)*w.contractedGain) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := by
  let c k := w.alignment*w.contractedCoefficient (k+1)
  have hc : HasSum (fun k => ‖c k‖) (∑' k : ℕ, ‖w.contractedCoefficient (k+1)‖) := by
    simpa only [c,norm_mul,w.alignment_norm,one_mul] using
      ((summable_nat_add_iff (f := fun k => ‖w.contractedCoefficient k‖) 1).2 w.contractedCoefficient_summable).hasSum
  have hs (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      HasSum (fun k : ℕ => c k*(r : ℂ)^(2*k+3))
        (w.alignedKernel r - (‖w.contractedCoefficient 0‖ : ℂ)*r) := by
    have hh := ((hasSum_nat_add_iff' 1).mpr (w.contractedCoefficient_radial r hr hr')).mul_left w.alignment
    simp only [Finset.sum_range_one, Nat.mul_zero, zero_add, pow_one, mul_sub, ← mul_assoc,
      w.alignment_lead, Nat.mul_add, Nat.mul_one] at hh
    exact hh
  obtain ⟨hb,hk,hg⟩ := comparison_of_kernel w.alignedKernel_valid hc hpay
    (disk_series_of_radial w.alignedKernel_charge hs)
  exact ⟨hb,hk,hk.trans_lt hg⟩

end AnalyticRounding
end Grothendieck
