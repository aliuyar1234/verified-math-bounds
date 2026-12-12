module

public import Track175.Grid

@[expose] public section

namespace Track175.Grid

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem grid_checked : cover 16 3342336 2949120 = true := by decide +kernel

end Track175.Grid
