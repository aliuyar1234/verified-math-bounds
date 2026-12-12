module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0205 : List Link := [
  ⟨250, -2482991149, 0⟩,
  ⟨375, -5208947670, 6937003608⟩,
  ⟨500, -510846116, 0⟩,
  ⟨478, 1, 8627769804⟩]

noncomputable def c0205Word : ℤ := weightedColumns% "93750,93750,-2482991149;15625,93750,-5208947670;-93750,93750,-510846116;-72234,93750,1"

theorem c0205Checked : Certified 125 375 c0205 c0205Word :=
  ⟨columns% "93750,93750,-2482991149;15625,93750,-5208947670;-93750,93750,-510846116;-72234,93750,1", by decide +kernel⟩

end Track175.Words.Data
