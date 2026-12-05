import MinimumOverlap.Residuals.Full0.Cache
import MinimumOverlap.Leaves.Leaf0
import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model sourceTree cached i) 503 Leaf0.cfg.wa (Leaf0.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source0
