import MinimumOverlap.Models.Trees2.Block3
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal3At0 : Stats := ⟨(Int.ofNat (hexNat% "bb0091fc5900c5d14f6f833fbb00000000000" : Nat)), 260643064281000943404949702705152000000000000, true⟩
theorem cutTotal3At0_checked : cutBlock3.endStats 500 0=cutTotal3At0 := by decide +kernel

def cutTotal3At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At1_checked : cutBlock3.endStats 500 1=cutTotal3At1 := by decide +kernel

def cutTotal3At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At2_checked : cutBlock3.endStats 500 2=cutTotal3At2 := by decide +kernel

def cutTotal3At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal3At502_checked : cutBlock3.endStats 500 502=cutTotal3At502 := by decide +kernel

end MinimumOverlap.Certificate.Source2
