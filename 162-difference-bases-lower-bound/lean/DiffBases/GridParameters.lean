import DiffBases.GridArithmetic
import DiffBases.GridSteps

namespace DiffBases.KernelGrid

def Polynomial.curvature (p : Polynomial) : ℚ := (p.modes.map (fun v ↦ v.term.curvature)).sum/p.normalization
def Polynomial.atZero (p : Polynomial) : ℚ := (p.zero+p.shift+(p.modes.map Mode.c).sum)/p.normalization
noncomputable def Polynomial.value (p : Polynomial) (x : ℝ) : ℝ :=
  (kernelValue (p.zero:ℚ) (p.modes.map Mode.term) x+p.shift)/p.normalization

def IntervalCheck.parameters (t : IntervalCheck) (p : Polynomial) : Bool :=
  let n := t.extent
  decide (0 < p.precision ∧ 0 < p.grid ∧ 0 < p.normalization ∧ (12*(n:ℤ) ≤ p.precision) ∧
    -(n:ℤ) ≤ t.left ∧ t.right ≤ n) &&
  p.modes.all (fun v ↦ v.term.valid && stepCheck p.precision v.step (v.frequency/(p.grid:ℚ))) &&
  decide (t.level*p.normalization-p.shift ≤ (t.lowest:ℚ)/(p.precision:ℚ) -
    ((p.modes.map Mode.weight).sum:ℚ)*(12*(n:ℚ)/(p.precision:ℚ)) -
    (p.modes.map (fun v ↦ v.term.curvature)).sum/(4*(p.grid:ℚ)^2))

end DiffBases.KernelGrid
