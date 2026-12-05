import MinimumOverlap.Residuals.Full2.Check

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full64 : packedRowOK 64=true := by decide +kernel

theorem full65 : packedRowOK 65=true := by decide +kernel

theorem full66 : packedRowOK 66=true := by decide +kernel

theorem full67 : packedRowOK 67=true := by decide +kernel

theorem full68 : packedRowOK 68=true := by decide +kernel

theorem full69 : packedRowOK 69=true := by decide +kernel

theorem full70 : packedRowOK 70=true := by decide +kernel

theorem full71 : packedRowOK 71=true := by decide +kernel

end MinimumOverlap.Certificate.Source2
