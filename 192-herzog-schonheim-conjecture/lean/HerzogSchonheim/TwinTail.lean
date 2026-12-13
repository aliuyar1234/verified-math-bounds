module

public import HerzogSchonheim.TwinChecks

/-! # Exact prices for the two higher prime coordinates -/

public section
namespace HerzogSchonheim.Exponents.TwinChecks

set_option maxHeartbeats 14000000

theorem even : TailCheck [2] [24,30,32,36,40,50,54] [4,6,10] [2] := by
  decide +kernel

theorem three : TailCheck [3] [24,27,30,36,45] [3] [3] := by
  decide +kernel

theorem five : TailCheck [5] [25,30,40,45] [5] [5] := by
  decide +kernel

theorem wo6 : TailCheck [10,15] [30,40,45,50] [3,4,5] [2,3,5] := by
  decide +kernel

theorem with10 : TailCheck [6,10,15] [24,30,36,40,45,50,54] [4,6,10,15] [2,15] := by
  decide +kernel

theorem with15 : TailCheck [6,15] [24,30,36,45,54] [3,10] [3,10] := by
  decide +kernel

theorem only6 : TailCheck [6] [24,30,36,54] [3,4,10] [2,3] := by
  decide +kernel

end HerzogSchonheim.Exponents.TwinChecks
