import MinimumOverlap.Models.Trees2.Block2
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal2At0 : Stats := ⟨(Int.ofNat (hexNat% "167cd2f30f9d345d58523ea199d00000000000" : Nat)), 501490100203741292448977833164800000000000000, true⟩
theorem cutTotal2At0_checked : cutBlock2.endStats 500 0=cutTotal2At0 := by decide +kernel

def cutTotal2At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At1_checked : cutBlock2.endStats 500 1=cutTotal2At1 := by decide +kernel

def cutTotal2At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At2_checked : cutBlock2.endStats 500 2=cutTotal2At2 := by decide +kernel

def cutTotal2At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At502_checked : cutBlock2.endStats 500 502=cutTotal2At502 := by decide +kernel

end MinimumOverlap.Certificate.Source2
