import MinimumOverlap.Models.Source0
import MinimumOverlap.Threshold
import MinimumOverlap.Central

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Source0
open Forms
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev C := Certificate.R2.constants
def q : ℚ := (denominator:ℚ)*Binding.theta/(4*Binding.denominator)
def A : ℚ := model.square*(500:ℚ)^4
def B : ℚ := model.linear*(500:ℚ)^2
def K : ℚ := model.phase0+model.phase2/(12:ℚ)
def E (h : ℚ) : ℚ := K-A*(C.varianceCap+h^2)+B*h-4*model.penalty q

theorem binding_numbers :
    0<denominator ∧ 0≤A ∧ A=(denominator:ℚ)*C.alpha ∧ (model.energy:ℚ)=A*C.bessel ∧
    (model.trace:ℚ)=4*denominator*C.spin ∧ 4*denominator*C.base ≤ E lo ∧
    4*denominator*C.base ≤ E hi := by decide +kernel

theorem lag_scale : (List.range 1001).all (fun k => (model.lag[k]?.getD 0)*(1000*Binding.denominator) ==
    (denominator:ℤ)*(Binding.mu[k]?.getD 0))=true := by decide +kernel

end
end MinimumOverlap.Certificate.Source0
