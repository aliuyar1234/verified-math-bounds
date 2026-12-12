module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0202 : List Link := [
  ⟨48, 720079707, 11220548130⟩,
  ⟨78, 2828722421, 8946443291⟩,
  ⟨125, 130640, 7402029836⟩,
  ⟨203, -4060302033, 7075338649⟩,
  ⟨250, 139916740, 0⟩]

noncomputable def c0202Word : ℤ := weightedColumns% "28946,31250,720079707;25166,31250,2828722421;15625,31250,130640;-9959,31250,-4060302033;-31250,31250,139916740"

theorem c0202Checked : Certified 125 125 c0202 c0202Word :=
  ⟨columns% "28946,31250,720079707;25166,31250,2828722421;15625,31250,130640;-9959,31250,-4060302033;-31250,31250,139916740", by decide +kernel⟩

end Track175.Words.Data
