module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0008 : List Link := [
  ⟨702, 6663187, 0⟩,
  ⟨717, 1884710, 8175767279⟩,
  ⟨750, -1945524627, 6889978397⟩,
  ⟨798, 998533205, 0⟩]

noncomputable def c0008Word : ℤ := weightedColumns% "72000,72000,6663187;50715,72000,1884710;2304,72000,-1945524627;-72000,72000,998533205"

theorem c0008Checked : Certified 48 750 c0008 c0008Word :=
  ⟨columns% "72000,72000,6663187;50715,72000,1884710;2304,72000,-1945524627;-72000,72000,998533205", by decide +kernel⟩

end Track175.Words.Data
