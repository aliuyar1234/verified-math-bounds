import MinimumOverlap.Residuals.Full3.Cache
import MinimumOverlap.Leaves.Leaf3
import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model sourceTree cached i) 403 Leaf3.cfg.wa (Leaf3.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source3
