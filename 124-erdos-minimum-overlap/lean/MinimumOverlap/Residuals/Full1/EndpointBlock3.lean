import MinimumOverlap.Models.Trees1.Block3
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal3At0 : Stats := ⟨(Int.ofNat (hexNat% "4951f5fea283cdd6d8ba4d3580000000000" : Nat)), 399192920483603521388793932170490019840000, true⟩
theorem cutTotal3At0_checked : cutBlock3.endStats 360 0=cutTotal3At0 := by decide +kernel

def cutTotal3At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At1_checked : cutBlock3.endStats 360 1=cutTotal3At1 := by decide +kernel

def cutTotal3At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At2_checked : cutBlock3.endStats 360 2=cutTotal3At2 := by decide +kernel

def cutTotal3At362 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At362_checked : cutBlock3.endStats 360 362=cutTotal3At362 := by decide +kernel

end MinimumOverlap.Certificate.Source1
