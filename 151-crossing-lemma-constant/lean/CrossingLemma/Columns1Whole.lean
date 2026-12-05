import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
theorem validColumns1Whole : verifies (groups 1 false) Columns1Whole = true := by decide +kernel
end CrossingLemma.Disk
