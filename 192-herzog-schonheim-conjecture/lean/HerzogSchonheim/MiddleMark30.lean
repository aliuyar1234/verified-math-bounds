module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_both30 : Tree :=
  .split [3]
    (.finish [21,24,27,36,45,75] [(0,[21])])
    (.split [7]
      (.finish [21,28,35,49] [(0,[21,28,35,49])])
      (.split [2,5]
        (.split [2,7]
          (.finish [24,28,32,35,36,40,42,50,54,98] [(0,[28,35,42,98])])
          (.finish [24,25,35,36,40,42,45,54] [(0,[35,42])]))
        (.split [2,7]
          (.split [2,3]
            (.finish [21,24,28,36,54,98] [(0,[21,28,98])])
            (.finish [21,28,35,60,90,98] [(0,[21,28,35,98])]))
          (.finish [21,24,35,36,45,54,75] [(0,[21,35])]))))

theorem exact_both30 : tree_both30.check [7] (1/3) [21,24,25,27,28,32,35,36,40,45,49,60] = true := by decide +kernel

def tree_mark30 : Tree :=
  .split [3]
    (.finish [24,27,36,42,45,63,75,147] [(0,[42,63,147])])
    (.split [2]
      (.finish [24,28,32,36,40,42,50,54,98] [(0,[28,42,98])])
      (.split [2,3]
        (.split [2,5]
          (.finish [24,28,36,40,42,45,50,54,75,98] [(0,[28,42,98])])
          (.finish [24,28,36,42,45,54,63,75,98,147] [(0,[28,42,63,98,147])]))
        (.split [2,5]
          (.finish [25,28,35,40,42,45,60,98] [(0,[28,35,42,98])])
          (.finish [28,35,42,45,49,60,63,75] [(0,[28,35,42,49,63])]))))

theorem exact_mark30 : tree_mark30.check [7] (1/4) [24,25,27,28,32,35,36,40,42,45,49,60,63] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
