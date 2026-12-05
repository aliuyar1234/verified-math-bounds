import DiffBases.OverlapKernelData

namespace DiffBases.KernelGrid.Data

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem overlap1_nodes : overlap1Intervals.all (fun t ↦ t.passes overlap1) = true := by decide +kernel

theorem overlap2_nodes : overlap2Intervals.all (fun t ↦ t.passes overlap2) = true := by decide +kernel

theorem overlap3_nodes : overlap3Intervals.all (fun t ↦ t.passes overlap3) = true := by decide +kernel

theorem overlap4_nodes : overlap4Intervals.all (fun t ↦ t.passes overlap4) = true := by decide +kernel

theorem overlap5_nodes : overlap5Intervals.all (fun t ↦ t.passes overlap5) = true := by decide +kernel

theorem overlap6_nodes : overlap6Intervals.all (fun t ↦ t.passes overlap6) = true := by decide +kernel

end DiffBases.KernelGrid.Data
