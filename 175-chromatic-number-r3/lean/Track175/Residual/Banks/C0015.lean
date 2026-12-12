module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0015 : List Link := [
  ⟨1202, 1253761703, 0⟩,
  ⟨1217, 5022192, 8138127853⟩,
  ⟨1250, -2990892068, 6888871085⟩,
  ⟨1298, 1906196, 0⟩]

noncomputable def c0015Word : ℤ := weightedColumns% "120000,120000,1253761703;83715,120000,5022192;2304,120000,-2990892068;-120000,120000,1906196"

theorem c0015Checked : Certified 48 1250 c0015 c0015Word :=
  ⟨columns% "120000,120000,1253761703;83715,120000,5022192;2304,120000,-2990892068;-120000,120000,1906196", by decide +kernel⟩

end Track175.Words.Data
