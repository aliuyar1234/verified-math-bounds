module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0016 : List Link := [
  ]

noncomputable def c0016Word : ℤ := 0

theorem c0016Checked : Certified 48 1375 c0016 c0016Word :=
  ⟨[], by decide +kernel⟩

end Track175.Words.Data
