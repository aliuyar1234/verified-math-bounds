import DiffBases.PrunedKernelData
import DiffBases.GridParameters

namespace DiffBases.KernelGrid.Data

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pruned_parameters : prunedIntervals.all (fun t ↦ t.parameters pruned) = true := by decide +kernel

end DiffBases.KernelGrid.Data
