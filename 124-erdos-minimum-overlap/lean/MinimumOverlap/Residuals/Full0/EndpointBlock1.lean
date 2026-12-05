import MinimumOverlap.Models.Trees0.Block1
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal1At0 : Stats := ⟨(Int.ofNat (hexNat% "82a661001da8c4a555bae15255100000000000" : Nat)), 2913590522817244173973382999572480000000000000, true⟩
theorem cutTotal1At0_checked : cutBlock1.endStats 500 0=cutTotal1At0 := by decide +kernel

def cutTotal1At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At1_checked : cutBlock1.endStats 500 1=cutTotal1At1 := by decide +kernel

def cutTotal1At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At2_checked : cutBlock1.endStats 500 2=cutTotal1At2 := by decide +kernel

def cutTotal1At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At502_checked : cutBlock1.endStats 500 502=cutTotal1At502 := by decide +kernel

end MinimumOverlap.Certificate.Source0
