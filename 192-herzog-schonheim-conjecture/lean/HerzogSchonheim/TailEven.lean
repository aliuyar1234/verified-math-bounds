module

public import HerzogSchonheim.TailTree

/-! # Exact prices for the tail starting at fifteen -/

public section
namespace HerzogSchonheim.Exponents.TailRow

set_option maxHeartbeats 14000000

theorem evenA : GoodRow [2] [2] [16,18] [20,24,28,30,32,36,42,54,98] (2741/17640) := by
  decide +kernel

theorem evenB : GoodRow [2] [2] [16,20,50] [18,24,28,30,32,40,42,98] (923/5880) := by
  decide +kernel

theorem evenC : GoodRow [2] [2] [18,20] [16,24,28,30,36,42,50,54,98] (6947/44100) := by
  decide +kernel

theorem evenSmall : GoodRow [2] [8,10,12,18] [] [16,18,20,24,30,56,70,84] (103/630) := by
  decide +kernel

end HerzogSchonheim.Exponents.TailRow
