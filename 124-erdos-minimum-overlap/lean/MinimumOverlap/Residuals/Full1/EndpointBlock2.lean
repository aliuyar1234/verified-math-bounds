import MinimumOverlap.Models.Trees1.Block2
import MinimumOverlap.CutTotals
import MinimumOverlap.Hex

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cutTotal2At0 : Stats := ⟨(Int.ofNat (hexNat% "113b128df77b42b6c4418325800000000000" : Nat)), 1501010183725561627286510090691991830528000, true⟩
theorem cutTotal2At0_checked : cutBlock2.endStats 360 0=cutTotal2At0 := by decide +kernel

def cutTotal2At1 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At1_checked : cutBlock2.endStats 360 1=cutTotal2At1 := by decide +kernel

def cutTotal2At2 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At2_checked : cutBlock2.endStats 360 2=cutTotal2At2 := by decide +kernel

def cutTotal2At362 : Stats := ⟨(Int.ofNat (hexNat% "0" : Nat)), 0, true⟩
theorem cutTotal2At362_checked : cutBlock2.endStats 360 362=cutTotal2At362 := by decide +kernel

end MinimumOverlap.Certificate.Source1
