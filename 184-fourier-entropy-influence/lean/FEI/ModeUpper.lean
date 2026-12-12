module

public import FEI.Curvature

/-! A logarithmic majorant of the biased pivotal loss for ratios at least one. -/
@[expose] public section
noncomputable section
namespace FEI
open Real

def modeUpper (a y : ℝ) :=
  3 + 2 * log y + 2 * a / (3*y) - (1+a^2)/(6*y^2) + (a+a^3)/(15*y^3)

end FEI
