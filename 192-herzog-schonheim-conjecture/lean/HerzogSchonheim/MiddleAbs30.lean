module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_abs30 : Tree :=
  .split [3]
    (.finish [21,24,27,36,45,75] [(72,[21]),
      (0,[84,105,126,147,189])])
    (.split [7]
      (.finish [21,35,49,56] [(0,[21,35,49,56])])
      (.split [5]
        (.finish [25,35,40,45,60] [(0,[35])])
        (.split [2,5]
          (.split [2,3]
            (.split [2,7]
              (.finish [24,32,36,40,42,50,54,56,70,98] [(72,[42,56,70,98]),
                (168,[84,98,105,112,126,140]),
                (0,[196,210,224,252,280,294,315,336,350,378,686])])
              (.finish [24,36,40,42,45,50,54,70,75] [(0,[42,70])]))
            (.finish [35,40,42,45,50,56,60,75,98] [(0,[35,42,56,98])]))
          (.split [2,3]
            (.split [2,7]
              (.finish [21,24,36,54,56,70,98] [(38,[21,56,70,98]),
                (68,[42,56,63,70,98,147]),
                (140,[70,84,98,105,112,126,147,189]),
                (0,[147,168,189,196,210,224,252,280,315,350,686])])
              (.finish [21,24,36,45,54,70,75] [(67,[21,70]),
                (0,[70,84,105,126,147,189])]))
            (.finish [21,35,45,56,60,75,98] [(62,[21,35,56,98]),
              (0,[63,70,84,98,105,112,147])])))))

theorem exact_abs30 : tree_abs30.check [7] (0) [21,24,25,27,32,35,36,40,45,49,56,60] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
