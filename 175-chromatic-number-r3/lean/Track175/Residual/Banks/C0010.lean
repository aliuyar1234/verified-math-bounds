module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0010 : List Link := [
  ⟨897, 187854764, 0⟩,
  ⟨912, 44065622, 8156290771⟩,
  ⟨945, 3600893974, 6889517837⟩,
  ⟨978, 51450088755, 8014733043⟩,
  ⟨993, 1341077333, 0⟩]

noncomputable def c0010Word : ℤ := weightedColumns% "90720,90720,187854764;63585,90720,44065622;2304,90720,3600893974;-61155,90720,51450088755;-90720,90720,1341077333"

theorem c0010Checked : Certified 48 945 c0010 c0010Word :=
  ⟨columns% "90720,90720,187854764;63585,90720,44065622;2304,90720,3600893974;-61155,90720,51450088755;-90720,90720,1341077333", by decide +kernel⟩

end Track175.Words.Data
