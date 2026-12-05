import MinimumOverlap.Residuals.Full5.Check

namespace MinimumOverlap.Certificate.Source5
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full8 : packedRowOK 8=true := by decide +kernel

theorem full9 : packedRowOK 9=true := by decide +kernel

theorem full10 : packedRowOK 10=true := by decide +kernel

theorem full11 : packedRowOK 11=true := by decide +kernel

theorem full12 : packedRowOK 12=true := by decide +kernel

theorem full13 : packedRowOK 13=true := by decide +kernel

theorem full14 : packedRowOK 14=true := by decide +kernel

theorem full15 : packedRowOK 15=true := by decide +kernel

end MinimumOverlap.Certificate.Source5
