module

public import Track175.Residual.Low

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem range1056 : testRange lowMatrix 1056 24 = true := by decide +kernel

end Track175.Words
