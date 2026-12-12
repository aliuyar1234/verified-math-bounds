module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0115 : List Link := [
  ⟨1172, 1443817603, 0⟩,
  ⟨1187, 23044818, 9088505529⟩,
  ⟨1250, 9320767991, 6889988006⟩,
  ⟨1293, 1184159, 7479162765⟩,
  ⟨1328, 1530851, 0⟩]

noncomputable def c0115Word : ℤ := weightedColumns% "195000,195000,1443817603;159615,195000,23044818;6084,195000,9320767991;-103265,195000,1184159;-195000,195000,1530851"

theorem c0115Checked : Certified 78 1250 c0115 c0115Word :=
  ⟨columns% "195000,195000,1443817603;159615,195000,23044818;6084,195000,9320767991;-103265,195000,1184159;-195000,195000,1530851", by decide +kernel⟩

end Track175.Words.Data
