module

public import HerzogSchonheim.Pack

/-! # Exact prices for the additional tail rows -/

public section
namespace HerzogSchonheim.Exponents.TailRow
set_option maxHeartbeats 20000000

theorem oneA : GoodRow [6] [2,3] [18] [21,24,28,30,36,54,98] (617/4410) := by
  decide +kernel

theorem threeA : GoodRow [3] [3] [15] [18,21,24,27,30] (13/90) := by
  decide +kernel

theorem threeB : GoodRow [3] [3] [21] [15,18,24,27,42,63,147] (661/4410) := by
  decide +kernel

theorem tripleA : GoodRow [6,10,15] [6,10,15] [15] [18,20,24,30,42,70] (1/7) := by
  decide +kernel

theorem twoEven : GoodRow [2] [2] [16,18,20] [24,28,30,32,36,40,42,50,54,98] (12949/88200) := by
  decide +kernel

theorem evenD : GoodRow [2] [10,12,16,18] [18] [16,20,24,30,36,54,70,84,126] (121/840) := by
  decide +kernel

theorem twoDouble : GoodRow [6,15] [3,10] [15,18] [21,24,30,36,45,54,70] (9/70) := by
  decide +kernel

theorem threeDouble : GoodRow [6,15] [3,10] [18,21] [15,24,36,42,54,63,70,147] (197/1470) := by
  decide +kernel

theorem tripleB : GoodRow [6,10,15] [6,10,15] [18,42] [15,20,24,36,54,70,84,126,294] (109/735) := by
  decide +kernel

theorem sixteenPairs : GoodRow [8] [2] [15] [16,24,28,42,98] (6/49) := by
  decide +kernel

theorem sixteenPrim : GoodRow [8,20,30] [8,20,30] [15] [16,20,24,30,56] (101/840) := by
  decide +kernel

theorem eighteen : GoodRow [9,16] [9,12,16] [15,16] [18,27,32,48,63,84,112] (31/252) := by
  decide +kernel

theorem twenty : GoodRow [10,45,16] [10,45,6,16] [15,16,18] [20,30,32,42,45,48,70,112] (1/8) := by
  decide +kernel

end HerzogSchonheim.Exponents.TailRow
