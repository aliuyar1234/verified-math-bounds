module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0001 : List Link := [
  ⟨30, 696344, 0⟩,
  ⟨45, 400863, 9487050874⟩,
  ⟨48, -1953914549, 9021756835⟩,
  ⟨78, 519377987, 7061657023⟩,
  ⟨125, 4389025936, 13593931018⟩,
  ⟨126, 811336, 0⟩]

noncomputable def c0001Word : ℤ := weightedColumns% "7488,7488,696344;6363,7488,400863;6084,7488,-1953914549;2304,7488,519377987;-7237,7488,4389025936;-7488,7488,811336"

theorem c0001Checked : Certified 48 78 c0001 c0001Word :=
  ⟨columns% "7488,7488,696344;6363,7488,400863;6084,7488,-1953914549;2304,7488,519377987;-7237,7488,4389025936;-7488,7488,811336", by decide +kernel⟩

end Track175.Words.Data
