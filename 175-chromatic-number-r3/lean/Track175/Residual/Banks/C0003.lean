module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0003 : List Link := [
  ⟨155, 695872, 0⟩,
  ⟨170, 403406, 8468743137⟩,
  ⟨203, -590416911, 6912481703⟩,
  ⟨250, 4412989081, 14511693789⟩,
  ⟨251, 1033299, 0⟩]

noncomputable def c0003Word : ℤ := weightedColumns% "19488,19488,695872;14613,19488,403406;2304,19488,-590416911;-18987,19488,4412989081;-19488,19488,1033299"

theorem c0003Checked : Certified 48 203 c0003 c0003Word :=
  ⟨columns% "19488,19488,695872;14613,19488,403406;2304,19488,-590416911;-18987,19488,4412989081;-19488,19488,1033299", by decide +kernel⟩

end Track175.Words.Data
