import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packedSecond : testCached (groups 0 false) (groups 1 true) (groups 2 false) Columns0Whole Columns1Shared Columns2Whole true 7 8 7 = true := by decide +kernel
end CrossingLemma.Disk
