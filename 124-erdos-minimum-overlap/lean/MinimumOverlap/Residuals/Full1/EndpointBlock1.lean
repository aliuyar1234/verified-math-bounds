import MinimumOverlap.Models.Trees1.Block1
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal1At0 : Stats := ⟨(Int.ofNat (hexNat% "19267a53c3524117ac3c7f90400000000000" : Nat)), 2190900478974713573086933833671805763584000, true⟩
theorem cutTotal1At0_checked : cutBlock1.endStats 360 0=cutTotal1At0 := by decide +kernel

def cutTotal1At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At1_checked : cutBlock1.endStats 360 1=cutTotal1At1 := by decide +kernel

def cutTotal1At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At2_checked : cutBlock1.endStats 360 2=cutTotal1At2 := by decide +kernel

def cutTotal1At362 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At362_checked : cutBlock1.endStats 360 362=cutTotal1At362 := by decide +kernel

end MinimumOverlap.Certificate.Source1
