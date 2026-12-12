module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0108 : List Link := [
  ⟨672, 2681961, 0⟩,
  ⟨687, 1561030, 9171923212⟩,
  ⟨750, -4564432353, 6893008751⟩,
  ⟨793, 134414116, 7440105365⟩,
  ⟨828, 529145706, 0⟩]

noncomputable def c0108Word : ℤ := weightedColumns% "117000,117000,2681961;96615,117000,1561030;6084,117000,-4564432353;-60265,117000,134414116;-117000,117000,529145706"

theorem c0108Checked : Certified 78 750 c0108 c0108Word :=
  ⟨columns% "117000,117000,2681961;96615,117000,1561030;6084,117000,-4564432353;-60265,117000,134414116;-117000,117000,529145706", by decide +kernel⟩

end Track175.Words.Data
