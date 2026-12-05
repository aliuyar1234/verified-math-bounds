import MinimumOverlap.Residuals.Full4.Cache
import MinimumOverlap.Leaves.Leaf4
import MinimumOverlap.NoCutsResidual

namespace MinimumOverlap.Certificate.Source4
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model neutralTree cached i) 143 Leaf4.cfg.wa (Leaf4.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source4
