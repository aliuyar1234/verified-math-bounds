module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0101 : List Link := [
  ⟨15, 335316, 15745505382⟩,
  ⟨48, -519221166, 9002012465⟩,
  ⟨78, 76694, 7402029836⟩,
  ⟨121, 197964, 6961400400⟩,
  ⟨125, -148124767, 7034840941⟩,
  ⟨156, 955705, 0⟩]

noncomputable def c0101Word : ℤ := weightedColumns% "11943,12168,335316;9864,12168,-519221166;6084,12168,76694;-2473,12168,197964;-3457,12168,-148124767;-12168,12168,955705"

theorem c0101Checked : Certified 78 78 c0101 c0101Word :=
  ⟨columns% "11943,12168,335316;9864,12168,-519221166;6084,12168,76694;-2473,12168,197964;-3457,12168,-148124767;-12168,12168,955705", by decide +kernel⟩

end Track175.Words.Data
