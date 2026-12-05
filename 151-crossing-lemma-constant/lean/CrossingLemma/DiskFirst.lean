import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packedFirst : testCached (groups 0 true) (groups 1 false) (groups 2 false) Columns0Shared Columns1Whole Columns2Whole true 8 7 7 = true := by decide +kernel
end CrossingLemma.Disk
