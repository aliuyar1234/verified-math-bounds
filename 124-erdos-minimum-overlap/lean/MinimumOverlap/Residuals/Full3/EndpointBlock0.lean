import MinimumOverlap.Models.Trees3.Block0
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal0At0 : Stats := ⟨(Int.ofNat (hexNat% "3b35f2da6570528b17a2b2d6c00000000000" : Nat)), 5157982642573781871041560949502771200000000, true⟩
theorem cutTotal0At0_checked : cutBlock0.endStats 400 0=cutTotal0At0 := by decide +kernel

def cutTotal0At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At1_checked : cutBlock0.endStats 400 1=cutTotal0At1 := by decide +kernel

def cutTotal0At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At2_checked : cutBlock0.endStats 400 2=cutTotal0At2 := by decide +kernel

def cutTotal0At402 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At402_checked : cutBlock0.endStats 400 402=cutTotal0At402 := by decide +kernel

end MinimumOverlap.Certificate.Source3
