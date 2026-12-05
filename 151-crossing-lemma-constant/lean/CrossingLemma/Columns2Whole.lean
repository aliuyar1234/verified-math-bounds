import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
theorem validColumns2Whole : verifies (groups 2 false) Columns2Whole = true := by decide +kernel
end CrossingLemma.Disk
