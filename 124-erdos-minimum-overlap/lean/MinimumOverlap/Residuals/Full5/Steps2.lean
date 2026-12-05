import MinimumOverlap.Residuals.Full5.Windows

namespace MinimumOverlap.Certificate.Source5
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem window96_ok : correctWindow model win 96=true := by decide +kernel

theorem window97_ok : correctWindow model win 97=true := by decide +kernel

theorem window98_ok : correctWindow model win 98=true := by decide +kernel

theorem window99_ok : correctWindow model win 99=true := by decide +kernel

theorem window100_ok : correctWindow model win 100=true := by decide +kernel

end MinimumOverlap.Certificate.Source5
