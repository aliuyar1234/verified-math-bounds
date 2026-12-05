import DiffBases.PrunedKernelData

namespace DiffBases.KernelGrid.Data

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pruned_nodes : prunedIntervals.all (fun t ↦ t.passes pruned) = true := by decide +kernel

end DiffBases.KernelGrid.Data
