import MinimumOverlap.Models.Trees3.Block8
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal8At0 : Stats := ⟨(Int.ofNat (hexNat% "2ba594a431f6665c94f47f8400000000000" : Nat)), 237635778993816643593140239020851200000000, true⟩
theorem cutTotal8At0_checked : cutBlock8.endStats 400 0=cutTotal8At0 := by decide +kernel

def cutTotal8At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal8At1_checked : cutBlock8.endStats 400 1=cutTotal8At1 := by decide +kernel

def cutTotal8At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal8At2_checked : cutBlock8.endStats 400 2=cutTotal8At2 := by decide +kernel

def cutTotal8At402 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal8At402_checked : cutBlock8.endStats 400 402=cutTotal8At402 := by decide +kernel

end MinimumOverlap.Certificate.Source3
