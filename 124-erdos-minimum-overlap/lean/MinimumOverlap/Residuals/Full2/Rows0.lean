import MinimumOverlap.Residuals.Full2.CertifiedEdges

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full0 : packedRowOK 0=true := checkedEndpoint0

theorem full1 : packedRowOK 1=true := checkedEndpoint1

theorem full2 : packedRowOK 2=true := checkedEndpoint2

theorem full3 : packedRowOK 3=true := by decide +kernel

theorem full4 : packedRowOK 4=true := by decide +kernel

theorem full5 : packedRowOK 5=true := by decide +kernel

theorem full6 : packedRowOK 6=true := by decide +kernel

theorem full7 : packedRowOK 7=true := by decide +kernel

end MinimumOverlap.Certificate.Source2
