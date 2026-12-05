import CrossingLemma.DiskData
namespace CrossingLemma.Disk
set_option maxHeartbeats 0 in
theorem validColumns2Shared : verifies (groups 2 true) Columns2Shared = true := by decide +kernel
end CrossingLemma.Disk
