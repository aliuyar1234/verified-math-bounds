import MinimumOverlap.Residuals.Full6.Cache
import MinimumOverlap.Leaves.Leaf6
import MinimumOverlap.NoCutsResidual

namespace MinimumOverlap.Certificate.Source6
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedRowOK (i : ℕ) := packedMatch (rowStats model neutralTree cached i) 83 Leaf6.cfg.wa (Leaf6.rowAt i).entries (2*matrixWeight)

end MinimumOverlap.Certificate.Source6
