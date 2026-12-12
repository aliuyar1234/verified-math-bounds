module

public import Track175.Residual.Low

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem range0144 : testRange lowMatrix 144 24 = true := by decide +kernel

end Track175.Words
