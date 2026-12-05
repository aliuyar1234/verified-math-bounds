import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packedThird : testCached (groups 0 false) (groups 1 false) (groups 2 true) Columns0Whole Columns1Whole Columns2Shared true 7 7 8 = true := by decide +kernel
end CrossingLemma.Disk
