module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0014 : List Link := [
  ⟨1077, 1384065309, 0⟩,
  ⟨1092, 8710906670, 8144223705⟩,
  ⟨1125, 1780473652, 6889098636⟩,
  ⟨1173, 5815795, 0⟩]

noncomputable def c0014Word : ℤ := weightedColumns% "108000,108000,1384065309;75465,108000,8710906670;2304,108000,1780473652;-108000,108000,5815795"

theorem c0014Checked : Certified 48 1125 c0014 c0014Word :=
  ⟨columns% "108000,108000,1384065309;75465,108000,8710906670;2304,108000,1780473652;-108000,108000,5815795", by decide +kernel⟩

end Track175.Words.Data
