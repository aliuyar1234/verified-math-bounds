module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0002 : List Link := [
  ⟨77, 745638, 0⟩,
  ⟨78, -4335701366, 17208469008⟩,
  ⟨92, 378428, 8785879762⟩,
  ⟨125, -719947003, 6953388197⟩,
  ⟨173, 1486056, 0⟩]

noncomputable def c0002Word : ℤ := weightedColumns% "12000,12000,745638;11845,12000,-4335701366;9465,12000,378428;2304,12000,-719947003;-12000,12000,1486056"

theorem c0002Checked : Certified 48 125 c0002 c0002Word :=
  ⟨columns% "12000,12000,745638;11845,12000,-4335701366;9465,12000,378428;2304,12000,-719947003;-12000,12000,1486056", by decide +kernel⟩

end Track175.Words.Data
