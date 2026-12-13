module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_un30 : Tree :=
  .split [3]
    (.finish [21,24,27,36,45,75] [(0,[42,147])])
    (.split [5]
      (.finish [25,35,40,45,60] [(0,[140,210,245])])
      (.split [2,5]
        (.split [2,7]
          (.split [2,3]
            (.finish [24,28,32,36,40,42,50,54,98] [(38,[28,42,98]),
              (58,[42,56,98]),
              (111,[84,98,112,126,140]),
              (207,[112,126,140,168,196,210,294,686]),
              (0,[210,224,252,280,294,336,350,378,392,490,686])])
            (.finish [28,35,40,42,50,60,90,98] [(0,[28,42,98])]))
          (.finish [24,35,36,40,42,45,50,54,75] [(0,[42,140,245])]))
        (.split [2,3]
          (.split [2,7]
            (.finish [21,24,28,36,54,98] [(48,[28,42,98,147]),
              (112,[56,84,98,126,147]),
              (0,[126,140,147,168,196,210,224,686])])
            (.finish [21,24,36,45,54,70,75] [(0,[42,140,147,490])]))
          (.finish [21,28,35,45,49,60,75] [(57,[28,42,49]),
            (0,[84,98,112,126,140,147,343])]))))

theorem exact_un30 : tree_un30.check [28,42,49,350] (0) [21,24,25,27,28,32,35,36,40,45,49,60] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
