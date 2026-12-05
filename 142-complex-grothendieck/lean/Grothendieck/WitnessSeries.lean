import Grothendieck.AnalyticRounding

namespace Grothendieck.Witness

noncomputable def rounding : AnalyticRounding :=
  ⟨sixRowKernel,sixRowContinuation,sixRowKernel_valid,sixRowKernel_charge,
    sixRowContinuation_analytic,sixRowContinuation_real⟩

abbrev contraction := AnalyticRounding.contraction

noncomputable def contractedCoefficient := rounding.contractedCoefficient

theorem contractedCoefficient_summable : Summable (fun k => ‖contractedCoefficient k‖) :=
  rounding.contractedCoefficient_summable

theorem contractedCoefficient_radial (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    HasSum (fun k => contractedCoefficient k*(r : ℂ)^(2*k+1))
      (sixRowKernel ((contraction : ℂ)*r)) := rounding.contractedCoefficient_radial r hr hr'

noncomputable def contractedGain := rounding.contractedGain

theorem comparison_of_contracted_gain (hpay : 1 ≤ (candidate : ℝ)*contractedGain) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := rounding.comparison_of_contracted_gain hpay

end Grothendieck.Witness
