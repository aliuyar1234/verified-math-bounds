module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0013 : List Link := [
  ⟨1007, 116880009, 0⟩,
  ⟨1010, 21480234465, 11804836187⟩,
  ⟨1022, 19135089925, 8148268161⟩,
  ⟨1055, 2563169705, 6889257740⟩,
  ⟨1103, 36840264, 0⟩]

noncomputable def c0013Word : ℤ := weightedColumns% "101280,101280,116880009;95229,101280,21480234465;70845,101280,19135089925;2304,101280,2563169705;-101280,101280,36840264"

theorem c0013Checked : Certified 48 1055 c0013 c0013Word :=
  ⟨columns% "101280,101280,116880009;95229,101280,21480234465;70845,101280,19135089925;2304,101280,2563169705;-101280,101280,36840264", by decide +kernel⟩

end Track175.Words.Data
