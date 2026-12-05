import MinimumOverlap.Models.Trees0.Block5
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal5At0 : Stats := ⟨(Int.ofNat (hexNat% "170444ef68a52739593f47620b680000000000" : Nat)), 513289046139721568171418588282880000000000000, true⟩
theorem cutTotal5At0_checked : cutBlock5.endStats 500 0=cutTotal5At0 := by decide +kernel

def cutTotal5At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal5At1_checked : cutBlock5.endStats 500 1=cutTotal5At1 := by decide +kernel

def cutTotal5At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal5At2_checked : cutBlock5.endStats 500 2=cutTotal5At2 := by decide +kernel

def cutTotal5At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal5At502_checked : cutBlock5.endStats 500 502=cutTotal5At502 := by decide +kernel

end MinimumOverlap.Certificate.Source0
