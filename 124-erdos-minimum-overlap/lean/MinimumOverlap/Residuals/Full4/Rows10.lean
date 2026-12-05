import MinimumOverlap.Residuals.Full4.Check

namespace MinimumOverlap.Certificate.Source4
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full80 : packedRowOK 80=true := by decide +kernel

theorem full81 : packedRowOK 81=true := by decide +kernel

theorem full82 : packedRowOK 82=true := by decide +kernel

theorem full83 : packedRowOK 83=true := by decide +kernel

theorem full84 : packedRowOK 84=true := by decide +kernel

theorem full85 : packedRowOK 85=true := by decide +kernel

theorem full86 : packedRowOK 86=true := by decide +kernel

theorem full87 : packedRowOK 87=true := by decide +kernel

end MinimumOverlap.Certificate.Source4
