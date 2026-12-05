import MinimumOverlap.Residuals.Full3.Check

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full48 : packedRowOK 48=true := by decide +kernel

theorem full49 : packedRowOK 49=true := by decide +kernel

theorem full50 : packedRowOK 50=true := by decide +kernel

theorem full51 : packedRowOK 51=true := by decide +kernel

theorem full52 : packedRowOK 52=true := by decide +kernel

theorem full53 : packedRowOK 53=true := by decide +kernel

theorem full54 : packedRowOK 54=true := by decide +kernel

theorem full55 : packedRowOK 55=true := by decide +kernel

end MinimumOverlap.Certificate.Source3
