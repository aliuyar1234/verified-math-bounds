module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0104 : List Link := [
  ⟨172, 697752, 0⟩,
  ⟨187, 396236, 9673515801⟩,
  ⟨203, -2149929171, 8161829019⟩,
  ⟨250, -2283112393, 6930773052⟩,
  ⟨293, 228924, 7274418044⟩,
  ⟨328, 781747, 0⟩]

noncomputable def c0104Word : ℤ := weightedColumns% "39000,39000,697752;33615,39000,396236;27375,39000,-2149929171;6084,39000,-2283112393;-17265,39000,228924;-39000,39000,781747"

theorem c0104Checked : Certified 78 250 c0104 c0104Word :=
  ⟨columns% "39000,39000,697752;33615,39000,396236;27375,39000,-2149929171;6084,39000,-2283112393;-17265,39000,228924;-39000,39000,781747", by decide +kernel⟩

end Track175.Words.Data
