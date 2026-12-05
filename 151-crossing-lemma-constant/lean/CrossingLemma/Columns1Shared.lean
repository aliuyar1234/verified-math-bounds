import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
theorem validColumns1Shared : verifies (groups 1 true) Columns1Shared = true := by decide +kernel
end CrossingLemma.Disk
