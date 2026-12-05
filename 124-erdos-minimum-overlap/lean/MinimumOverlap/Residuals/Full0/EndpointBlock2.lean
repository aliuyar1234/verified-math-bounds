import MinimumOverlap.Models.Trees0.Block2
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal2At0 : Stats := ⟨(Int.ofNat (hexNat% "666a1af46958c2ec62f697eb5ea00000000000" : Nat)), 2283919084779052528113616001433600000000000000, true⟩
theorem cutTotal2At0_checked : cutBlock2.endStats 500 0=cutTotal2At0 := by decide +kernel

def cutTotal2At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At1_checked : cutBlock2.endStats 500 1=cutTotal2At1 := by decide +kernel

def cutTotal2At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At2_checked : cutBlock2.endStats 500 2=cutTotal2At2 := by decide +kernel

def cutTotal2At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At502_checked : cutBlock2.endStats 500 502=cutTotal2At502 := by decide +kernel

end MinimumOverlap.Certificate.Source0
