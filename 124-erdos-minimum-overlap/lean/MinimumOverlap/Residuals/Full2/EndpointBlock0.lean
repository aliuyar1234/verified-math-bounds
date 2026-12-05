import MinimumOverlap.Models.Trees2.Block0
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal0At0 : Stats := ⟨(Int.ofNat (hexNat% "ab1348bb09995352cf2a738c00000000000000" : Nat)), 3815107311327334003199411033735168000000000000, true⟩
theorem cutTotal0At0_checked : cutBlock0.endStats 500 0=cutTotal0At0 := by decide +kernel

def cutTotal0At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At1_checked : cutBlock0.endStats 500 1=cutTotal0At1 := by decide +kernel

def cutTotal0At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At2_checked : cutBlock0.endStats 500 2=cutTotal0At2 := by decide +kernel

def cutTotal0At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal0At502_checked : cutBlock0.endStats 500 502=cutTotal0At502 := by decide +kernel

end MinimumOverlap.Certificate.Source2
