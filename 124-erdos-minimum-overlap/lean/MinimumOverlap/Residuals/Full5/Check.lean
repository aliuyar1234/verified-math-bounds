import MinimumOverlap.Residuals.Full5.Cache
import MinimumOverlap.Leaves.Leaf5
import MinimumOverlap.NoCutsResidual

namespace MinimumOverlap.Certificate.Source5
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model neutralTree cached i) 103 Leaf5.cfg.wa (Leaf5.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source5
