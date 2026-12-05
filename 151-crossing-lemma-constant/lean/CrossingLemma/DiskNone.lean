import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packedNone : testCached (groups 0 false) (groups 1 false) (groups 2 false) Columns0Whole Columns1Whole Columns2Whole false 7 7 7 = true := by decide +kernel
end CrossingLemma.Disk
