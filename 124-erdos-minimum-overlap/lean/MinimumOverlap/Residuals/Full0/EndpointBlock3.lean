import MinimumOverlap.Models.Trees0.Block3
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal3At0 : Stats := ⟨(Int.ofNat (hexNat% "3b8d1f6e39cbcf3fb7a0ed32809c0000000000" : Nat)), 1328037494298233715596110646476800000000000000, true⟩
theorem cutTotal3At0_checked : cutBlock3.endStats 500 0=cutTotal3At0 := by decide +kernel

def cutTotal3At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At1_checked : cutBlock3.endStats 500 1=cutTotal3At1 := by decide +kernel

def cutTotal3At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At2_checked : cutBlock3.endStats 500 2=cutTotal3At2 := by decide +kernel

def cutTotal3At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At502_checked : cutBlock3.endStats 500 502=cutTotal3At502 := by decide +kernel

end MinimumOverlap.Certificate.Source0
