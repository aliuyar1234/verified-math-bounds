import MinimumOverlap.Residuals.Full2.Cache
import MinimumOverlap.Leaves.Leaf2
import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model sourceTree cached i) 503 Leaf2.cfg.wa (Leaf2.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source2
