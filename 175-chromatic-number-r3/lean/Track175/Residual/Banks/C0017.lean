module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0017 : List Link := [
  ]

noncomputable def c0017Word : ℤ := 0

theorem c0017Checked : Certified 48 1500 c0017 c0017Word :=
  ⟨[], by decide +kernel⟩

end Track175.Words.Data
