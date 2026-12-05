import MinimumOverlap.Models.Trees2.Block1
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal1At0 : Stats := ⟨(Int.ofNat (hexNat% "19cc9f796eb3ba69639df63fb3200000000000" : Nat)), 575343802601070562857283512958976000000000000, true⟩
theorem cutTotal1At0_checked : cutBlock1.endStats 500 0=cutTotal1At0 := by decide +kernel

def cutTotal1At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At1_checked : cutBlock1.endStats 500 1=cutTotal1At1 := by decide +kernel

def cutTotal1At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At2_checked : cutBlock1.endStats 500 2=cutTotal1At2 := by decide +kernel

def cutTotal1At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal1At502_checked : cutBlock1.endStats 500 502=cutTotal1At502 := by decide +kernel

end MinimumOverlap.Certificate.Source2
