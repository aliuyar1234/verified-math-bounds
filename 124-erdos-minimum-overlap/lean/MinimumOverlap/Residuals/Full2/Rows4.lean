import MinimumOverlap.Residuals.Full2.Check

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full32 : packedRowOK 32=true := by decide +kernel

theorem full33 : packedRowOK 33=true := by decide +kernel

theorem full34 : packedRowOK 34=true := by decide +kernel

theorem full35 : packedRowOK 35=true := by decide +kernel

theorem full36 : packedRowOK 36=true := by decide +kernel

theorem full37 : packedRowOK 37=true := by decide +kernel

theorem full38 : packedRowOK 38=true := by decide +kernel

theorem full39 : packedRowOK 39=true := by decide +kernel

end MinimumOverlap.Certificate.Source2
