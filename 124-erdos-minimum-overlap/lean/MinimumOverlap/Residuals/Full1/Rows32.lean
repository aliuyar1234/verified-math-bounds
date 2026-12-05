import MinimumOverlap.Residuals.Full1.Check

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem full256 : packedRowOK 256=true := by decide +kernel

theorem full257 : packedRowOK 257=true := by decide +kernel

theorem full258 : packedRowOK 258=true := by decide +kernel

theorem full259 : packedRowOK 259=true := by decide +kernel

theorem full260 : packedRowOK 260=true := by decide +kernel

theorem full261 : packedRowOK 261=true := by decide +kernel

theorem full262 : packedRowOK 262=true := by decide +kernel

theorem full263 : packedRowOK 263=true := by decide +kernel

end MinimumOverlap.Certificate.Source1
