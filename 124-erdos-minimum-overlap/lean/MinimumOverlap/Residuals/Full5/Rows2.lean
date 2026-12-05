import MinimumOverlap.Residuals.Full5.Check

namespace MinimumOverlap.Certificate.Source5
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full16 : packedRowOK 16=true := by decide +kernel

theorem full17 : packedRowOK 17=true := by decide +kernel

theorem full18 : packedRowOK 18=true := by decide +kernel

theorem full19 : packedRowOK 19=true := by decide +kernel

theorem full20 : packedRowOK 20=true := by decide +kernel

theorem full21 : packedRowOK 21=true := by decide +kernel

theorem full22 : packedRowOK 22=true := by decide +kernel

theorem full23 : packedRowOK 23=true := by decide +kernel

end MinimumOverlap.Certificate.Source5
