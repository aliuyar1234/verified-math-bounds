module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0206 : List Link := [
  ⟨375, -1851746551, 0⟩,
  ⟨500, -8509320388, 6915560222⟩,
  ⟨625, -648035655, 0⟩,
  ⟨603, 2, 8741649152⟩]

noncomputable def c0206Word : ℤ := weightedColumns% "125000,125000,-1851746551;15625,125000,-8509320388;-125000,125000,-648035655;-97984,125000,2"

theorem c0206Checked : Certified 125 500 c0206 c0206Word :=
  ⟨columns% "125000,125000,-1851746551;15625,125000,-8509320388;-125000,125000,-648035655;-97984,125000,2", by decide +kernel⟩

end Track175.Words.Data
