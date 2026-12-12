module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0006 : List Link := [
  ⟨452, 1071293, 0⟩,
  ⟨467, 626902, 8225147454⟩,
  ⟨500, -2189549996, 6892371541⟩,
  ⟨548, 286579929, 0⟩]

noncomputable def c0006Word : ℤ := weightedColumns% "48000,48000,1071293;34215,48000,626902;2304,48000,-2189549996;-48000,48000,286579929"

theorem c0006Checked : Certified 48 500 c0006 c0006Word :=
  ⟨columns% "48000,48000,1071293;34215,48000,626902;2304,48000,-2189549996;-48000,48000,286579929", by decide +kernel⟩

end Track175.Words.Data
