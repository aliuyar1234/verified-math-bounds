module

public import HerzogSchonheim.TailTree

/-! # Exact prices for the tail starting at fifteen -/

public section
namespace HerzogSchonheim.Exponents.TailRow

set_option maxHeartbeats 14000000

theorem mixedA : GoodRow [6,10] [2,15] [18] [20,24,28,30,36,42,54,98] (319/2205) := by
  decide +kernel

theorem mixedB : GoodRow [6,10] [2,15] [20,50] [18,24,28,30,40,42,98] (43/294) := by
  decide +kernel

theorem mixedSmall : GoodRow [6,10] [8,10,12,15,18,25] [] [18,20,24,30,56,70,84,105] (61/420) := by
  decide +kernel

end HerzogSchonheim.Exponents.TailRow
