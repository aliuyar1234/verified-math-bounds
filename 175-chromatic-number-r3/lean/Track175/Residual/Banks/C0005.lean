module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0005 : List Link := [
  ⟨327, 702013, 0⟩,
  ⟨342, 470002, 8276652787⟩,
  ⟨375, -933661730, 6895270554⟩,
  ⟨423, 3943090, 0⟩]

noncomputable def c0005Word : ℤ := weightedColumns% "36000,36000,702013;25965,36000,470002;2304,36000,-933661730;-36000,36000,3943090"

theorem c0005Checked : Certified 48 375 c0005 c0005Word :=
  ⟨columns% "36000,36000,702013;25965,36000,470002;2304,36000,-933661730;-36000,36000,3943090", by decide +kernel⟩

end Track175.Words.Data
