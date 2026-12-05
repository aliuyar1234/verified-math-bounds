import MinimumOverlap.Residuals.Full1.CertifiedEdges

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full360 : packedRowOK 360=true := by decide +kernel

theorem full361 : packedRowOK 361=true := by decide +kernel

theorem full362 : packedRowOK 362=true := checkedEndpoint362

end MinimumOverlap.Certificate.Source1
