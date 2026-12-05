import MinimumOverlap.Residuals.Full2.Check

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full192 : packedRowOK 192=true := by decide +kernel

theorem full193 : packedRowOK 193=true := by decide +kernel

theorem full194 : packedRowOK 194=true := by decide +kernel

theorem full195 : packedRowOK 195=true := by decide +kernel

theorem full196 : packedRowOK 196=true := by decide +kernel

theorem full197 : packedRowOK 197=true := by decide +kernel

theorem full198 : packedRowOK 198=true := by decide +kernel

theorem full199 : packedRowOK 199=true := by decide +kernel

end MinimumOverlap.Certificate.Source2
