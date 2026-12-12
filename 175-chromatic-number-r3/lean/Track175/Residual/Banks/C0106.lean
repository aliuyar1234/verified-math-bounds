module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0106 : List Link := [
  ⟨422, 629194, 0⟩,
  ⟨437, 581682, 9283871954⟩,
  ⟨500, -886277005, 6898787726⟩,
  ⟨543, 718104, 7394697519⟩,
  ⟨578, 74451719, 0⟩]

noncomputable def c0106Word : ℤ := weightedColumns% "78000,78000,629194;65115,78000,581682;6084,78000,-886277005;-38765,78000,718104;-78000,78000,74451719"

theorem c0106Checked : Certified 78 500 c0106 c0106Word :=
  ⟨columns% "78000,78000,629194;65115,78000,581682;6084,78000,-886277005;-38765,78000,718104;-78000,78000,74451719", by decide +kernel⟩

end Track175.Words.Data
