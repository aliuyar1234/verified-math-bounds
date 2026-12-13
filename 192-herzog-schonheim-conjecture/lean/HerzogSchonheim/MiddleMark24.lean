module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_both24 : Tree :=
  .split [3]
    (.finish [21,27,30,36,45,48] [(0,[21])])
    (.split [2,5]
      (.split [2,3]
        (.finish [28,30,32,36,40,42,45,48,50,54,98] [(0,[28,42,98])])
        (.finish [25,28,30,35,40,42,45,98] [(0,[28,35,42,98])]))
      (.split [2,3]
        (.finish [21,28,30,36,45,48,54,98] [(0,[21,28,98])])
        (.finish [21,28,30,35,45,49] [(0,[21,28,35,49])])))

theorem exact_both24 : tree_both24.check [7] (1/3) [21,25,27,28,30,32,35,36,40,45,48,49] = true := by decide +kernel

def tree_mark24 : Tree :=
  .split [3]
    (.finish [27,30,36,42,45,48,63,147] [(0,[42,63,147])])
    (.split [2,3]
      (.split [2,5]
        (.finish [28,30,32,36,40,42,45,48,50,54,98] [(0,[28,42,98])])
        (.finish [28,30,36,42,45,48,54,63,98,147] [(0,[28,42,63,98,147])]))
      (.split [2,5]
        (.finish [25,28,30,35,40,42,45,98] [(0,[28,35,42,98])])
        (.finish [28,30,35,42,45,49,63] [(0,[28,35,42,49,63])])))

theorem exact_mark24 : tree_mark24.check [7] (1/4) [25,27,28,30,32,35,36,40,42,45,48,49,63] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
