module

public import HerzogSchonheim.TailTree

/-! # Exact prices for the tail starting at fifteen -/

public section
namespace HerzogSchonheim.Exponents.TailRow

set_option maxHeartbeats 14000000

theorem three : GoodRow [3] [3] [] [15,18,21,24,27] (103/630) := by
  decide +kernel

theorem five : GoodRow [5] [5] [] [15,20,25,35] (22/175) := by
  decide +kernel

theorem double : GoodRow [6,15] [3,10] [] [15,18,21,24,70] (11/70) := by
  decide +kernel

theorem single : GoodRow [6] [2,3] [] [18,21,24,28,30,98] (229/1470) := by
  decide +kernel

theorem triple : GoodRow [6,10,15] [6,10,15] [] [15,18,20,24,42,70] (17/105) := by
  decide +kernel

theorem tenPair : GoodRow [10,15] [5,6] [] [15,20,35,42] (9/70) := by
  decide +kernel

theorem ten : GoodRow [10] [2,5] [] [20,28,30,35,42,98] (57/490) := by
  decide +kernel

theorem fifteen : GoodRow [15] [3,5] [] [15,21,35] (13/105) := by
  decide +kernel

theorem thirty : GoodRow [30] [2,3,5] [] [21,28,30,35,98] (82/735) := by
  decide +kernel

end HerzogSchonheim.Exponents.TailRow
