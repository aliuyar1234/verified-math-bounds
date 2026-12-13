module

public import HerzogSchonheim.TwinChecks

/-! # Exact prices for the two higher prime coordinates -/

public section
namespace HerzogSchonheim.Exponents.TwinChecks

set_option maxHeartbeats 14000000

theorem smallEven : SmallCheck 15 [2] [16,18,20,24,30] [8,10,12,18] := by
  decide +kernel

theorem smallThree : SmallCheck 15 [3] [15,18,24,27] [8,9,10,12,15,25] := by
  decide +kernel

theorem smallFive : SmallCheck 15 [5] [15,20,25] [8,9,10,12,15,25] := by
  decide +kernel

theorem smallMix : SmallCheck 15 [6,10,15] [15,18,20,24] [8,10,12,15,18,25] := by
  decide +kernel

theorem twelveEven : SmallCheck 12 [12,16,18,40] [12,16,18] [8,12,18] := by
  decide +kernel

theorem twelveMix : SmallCheck 12 [12,18,27,40,45] [12,18,27,40] [8,9,12] := by
  decide +kernel

end HerzogSchonheim.Exponents.TwinChecks
