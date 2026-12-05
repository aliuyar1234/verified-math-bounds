import MinimumOverlap.Residuals.Full2.CertifiedEdges

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full496 : packedRowOK 496=true := by decide +kernel

theorem full497 : packedRowOK 497=true := by decide +kernel

theorem full498 : packedRowOK 498=true := by decide +kernel

theorem full499 : packedRowOK 499=true := by decide +kernel

theorem full500 : packedRowOK 500=true := by decide +kernel

theorem full501 : packedRowOK 501=true := by decide +kernel

theorem full502 : packedRowOK 502=true := checkedEndpoint502

end MinimumOverlap.Certificate.Source2
