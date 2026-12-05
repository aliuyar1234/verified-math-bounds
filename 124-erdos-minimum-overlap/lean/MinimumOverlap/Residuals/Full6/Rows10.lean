import MinimumOverlap.Residuals.Full6.Check

namespace MinimumOverlap.Certificate.Source6
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full80 : packedRowOK 80=true := by decide +kernel

theorem full81 : packedRowOK 81=true := by decide +kernel

theorem full82 : packedRowOK 82=true := by decide +kernel

end MinimumOverlap.Certificate.Source6
