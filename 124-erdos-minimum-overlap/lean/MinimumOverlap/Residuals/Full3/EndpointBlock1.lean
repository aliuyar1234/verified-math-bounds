import MinimumOverlap.Models.Trees3.Block1
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal1At0 : Stats := ⟨(Int.ofNat (hexNat% "f4cf1015d3abb977de4716ad80000000000" : Nat)), 1332866099892593429587350283668684800000000, true⟩
theorem cutTotal1At0_checked : cutBlock1.endStats 400 0=cutTotal1At0 := by decide +kernel

def cutTotal1At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At1_checked : cutBlock1.endStats 400 1=cutTotal1At1 := by decide +kernel

def cutTotal1At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At2_checked : cutBlock1.endStats 400 2=cutTotal1At2 := by decide +kernel

def cutTotal1At402 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At402_checked : cutBlock1.endStats 400 402=cutTotal1At402 := by decide +kernel

end MinimumOverlap.Certificate.Source3
