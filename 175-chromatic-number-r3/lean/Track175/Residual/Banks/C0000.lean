module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0000 : List Link := [
  ⟨15, 352489, 12399136121⟩,
  ⟨48, 119221, 7402029836⟩,
  ⟨78, 1954231981, 7077381477⟩,
  ⟨96, 1443107, 0⟩]

noncomputable def c0000Word : ℤ := weightedColumns% "4383,4608,352489;2304,4608,119221;-1476,4608,1954231981;-4608,4608,1443107"

theorem c0000Checked : Certified 48 48 c0000 c0000Word :=
  ⟨columns% "4383,4608,352489;2304,4608,119221;-1476,4608,1954231981;-4608,4608,1443107", by decide +kernel⟩

end Track175.Words.Data
