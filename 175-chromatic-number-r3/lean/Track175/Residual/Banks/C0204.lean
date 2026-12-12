module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0204 : List Link := [
  ⟨125, -138064736, 0⟩,
  ⟨203, -847562121, 7668317596⟩,
  ⟨250, -12465769956, 7000328452⟩,
  ⟨375, 754934235, 0⟩]

noncomputable def c0204Word : ℤ := weightedColumns% "62500,62500,-138064736;36916,62500,-847562121;15625,62500,-12465769956;-62500,62500,754934235"

theorem c0204Checked : Certified 125 250 c0204 c0204Word :=
  ⟨columns% "62500,62500,-138064736;36916,62500,-847562121;15625,62500,-12465769956;-62500,62500,754934235", by decide +kernel⟩

end Track175.Words.Data
