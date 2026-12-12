module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0117 : List Link := [
  ]

noncomputable def c0117Word : ℤ := 0

theorem c0117Checked : Certified 78 1500 c0117 c0117Word :=
  ⟨[], by decide +kernel⟩

end Track175.Words.Data
