import DiffBases.OverlapKernelData
import DiffBases.GridParameters

namespace DiffBases.KernelGrid.Data

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem overlap1_parameters : overlap1Intervals.all (fun t ↦ t.parameters overlap1) = true := by decide +kernel

theorem overlap2_parameters : overlap2Intervals.all (fun t ↦ t.parameters overlap2) = true := by decide +kernel

theorem overlap3_parameters : overlap3Intervals.all (fun t ↦ t.parameters overlap3) = true := by decide +kernel

theorem overlap4_parameters : overlap4Intervals.all (fun t ↦ t.parameters overlap4) = true := by decide +kernel

theorem overlap5_parameters : overlap5Intervals.all (fun t ↦ t.parameters overlap5) = true := by decide +kernel

theorem overlap6_parameters : overlap6Intervals.all (fun t ↦ t.parameters overlap6) = true := by decide +kernel

end DiffBases.KernelGrid.Data
