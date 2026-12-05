import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
theorem validColumns0Shared : verifies (groups 0 true) Columns0Shared = true := by decide +kernel
end CrossingLemma.Disk
