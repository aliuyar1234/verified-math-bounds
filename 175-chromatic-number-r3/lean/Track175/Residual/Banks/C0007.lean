module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0007 : List Link := [
  ⟨577, 2715188, 0⟩,
  ⟨592, 948753, 8195356393⟩,
  ⟨625, -1956687659, 6890886173⟩,
  ⟨673, 557184428, 0⟩]

noncomputable def c0007Word : ℤ := weightedColumns% "60000,60000,2715188;42465,60000,948753;2304,60000,-1956687659;-60000,60000,557184428"

theorem c0007Checked : Certified 48 625 c0007 c0007Word :=
  ⟨columns% "60000,60000,2715188;42465,60000,948753;2304,60000,-1956687659;-60000,60000,557184428", by decide +kernel⟩

end Track175.Words.Data
