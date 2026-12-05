import MinimumOverlap.Residuals.Full5.Check

namespace MinimumOverlap.Certificate.Source5
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full96 : packedRowOK 96=true := by decide +kernel

theorem full97 : packedRowOK 97=true := by decide +kernel

theorem full98 : packedRowOK 98=true := by decide +kernel

theorem full99 : packedRowOK 99=true := by decide +kernel

theorem full100 : packedRowOK 100=true := by decide +kernel

theorem full101 : packedRowOK 101=true := by decide +kernel

theorem full102 : packedRowOK 102=true := by decide +kernel

end MinimumOverlap.Certificate.Source5
