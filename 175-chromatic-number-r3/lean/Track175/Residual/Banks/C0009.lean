module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0009 : List Link := [
  ⟨827, 9721323, 0⟩,
  ⟨842, 6976744, 8162162647⟩,
  ⟨875, -2494844077, 6889503421⟩,
  ⟨923, 3068549873, 0⟩]

noncomputable def c0009Word : ℤ := weightedColumns% "84000,84000,9721323;58965,84000,6976744;2304,84000,-2494844077;-84000,84000,3068549873"

theorem c0009Checked : Certified 48 875 c0009 c0009Word :=
  ⟨columns% "84000,84000,9721323;58965,84000,6976744;2304,84000,-2494844077;-84000,84000,3068549873", by decide +kernel⟩

end Track175.Words.Data
