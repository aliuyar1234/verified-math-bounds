import MinimumOverlap.Residuals.Full3.CertifiedEdges

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full400 : packedRowOK 400=true := by decide +kernel

theorem full401 : packedRowOK 401=true := by decide +kernel

theorem full402 : packedRowOK 402=true := checkedEndpoint402

end MinimumOverlap.Certificate.Source3
