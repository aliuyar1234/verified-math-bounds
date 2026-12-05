import MinimumOverlap.Residuals.Full3.Check

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full24 : packedRowOK 24=true := by decide +kernel

theorem full25 : packedRowOK 25=true := by decide +kernel

theorem full26 : packedRowOK 26=true := by decide +kernel

theorem full27 : packedRowOK 27=true := by decide +kernel

theorem full28 : packedRowOK 28=true := by decide +kernel

theorem full29 : packedRowOK 29=true := by decide +kernel

theorem full30 : packedRowOK 30=true := by decide +kernel

theorem full31 : packedRowOK 31=true := by decide +kernel

end MinimumOverlap.Certificate.Source3
