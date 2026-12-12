module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0316 : List Link := [
  ]

noncomputable def c0316Word : ℤ := 0

theorem c0316Checked : Certified 203 1375 c0316 c0316Word :=
  ⟨[], by decide +kernel⟩

end Track175.Words.Data
