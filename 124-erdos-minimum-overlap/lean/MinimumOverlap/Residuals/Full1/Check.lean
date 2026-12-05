import MinimumOverlap.Residuals.Full1.Cache
import MinimumOverlap.Leaves.Leaf1
import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model sourceTree cached i) 363 Leaf1.cfg.wa (Leaf1.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source1
