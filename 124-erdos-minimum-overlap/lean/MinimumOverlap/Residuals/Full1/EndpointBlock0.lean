import MinimumOverlap.Models.Trees1.Block0
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal0At0 : Stats := ⟨(Int.ofNat (hexNat% "846572a84256fcf18c67b605000000000000" : Nat)), 11533342667694289994478587122040520572928000, true⟩
theorem cutTotal0At0_checked : cutBlock0.endStats 360 0=cutTotal0At0 := by decide +kernel

def cutTotal0At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At1_checked : cutBlock0.endStats 360 1=cutTotal0At1 := by decide +kernel

def cutTotal0At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At2_checked : cutBlock0.endStats 360 2=cutTotal0At2 := by decide +kernel

def cutTotal0At362 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At362_checked : cutBlock0.endStats 360 362=cutTotal0At362 := by decide +kernel

end MinimumOverlap.Certificate.Source1
