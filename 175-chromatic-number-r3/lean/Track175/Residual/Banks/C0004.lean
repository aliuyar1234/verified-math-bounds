module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0004 : List Link := [
  ⟨202, 988805, 0⟩,
  ⟨203, -4491504598, 16106376593⟩,
  ⟨217, 435242, 8386113648⟩,
  ⟨250, -2809629864, 6904362827⟩,
  ⟨298, 799710, 0⟩]

noncomputable def c0004Word : ℤ := weightedColumns% "24000,24000,988805;23595,24000,-4491504598;17715,24000,435242;2304,24000,-2809629864;-24000,24000,799710"

theorem c0004Checked : Certified 48 250 c0004 c0004Word :=
  ⟨columns% "24000,24000,988805;23595,24000,-4491504598;17715,24000,435242;2304,24000,-2809629864;-24000,24000,799710", by decide +kernel⟩

end Track175.Words.Data
