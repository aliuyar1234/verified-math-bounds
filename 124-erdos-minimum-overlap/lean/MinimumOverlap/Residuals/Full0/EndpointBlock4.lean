import MinimumOverlap.Models.Trees0.Block4
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal4At0 : Stats := ⟨(Int.ofNat (hexNat% "1fe2bc374c6b55d544bfa2c1b5b80000000000" : Nat)), 711074524364339617204718754856960000000000000, true⟩
theorem cutTotal4At0_checked : cutBlock4.endStats 500 0=cutTotal4At0 := by decide +kernel

def cutTotal4At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal4At1_checked : cutBlock4.endStats 500 1=cutTotal4At1 := by decide +kernel

def cutTotal4At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal4At2_checked : cutBlock4.endStats 500 2=cutTotal4At2 := by decide +kernel

def cutTotal4At502 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal4At502_checked : cutBlock4.endStats 500 502=cutTotal4At502 := by decide +kernel

end MinimumOverlap.Certificate.Source0
