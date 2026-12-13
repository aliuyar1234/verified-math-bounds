module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_pure : Tree :=
  .split [2]
    (.finish [16,20,24,30,36,54] [(0,[112,140,168,210,252,378])])
    (.split [2,3]
      (.split [2,7]
        (.finish [20,24,30,36,54,105,112,189] [(0,[105,112,140,168,189,252])])
        (.split [2,5]
          (.finish [15,20,24,36,54] [(210,[105,140,168,252,378]),
            (0,[252,280,315,336,350,378,420,525,735,980,1176])])
          (.finish [15,24,27,36,140] [(0,[105,140,168,189,252])])))
      (.finish [15,20,25,112,168,189,252] [(0,[105,112,140,168,175,189,252])]))

theorem exact_pure : tree_pure.check [7] (0) [15,16,20,24,25,27,30,36] = true := by decide +kernel

def tree_fifteen : Tree :=
  .finish [15,21,35] [(42,[21,35]),
    (126,[63,70,84,105,147,245]),
    (0,[140,147,168,175,189,210,245,252,315])]

theorem exact_fifteen : tree_fifteen.check [7] (0) [15,21,35] = true := by decide +kernel

def tree_sixteen : Tree :=
  .finish [16,24,28,42,98] [(100,[28,42,98]),
    (0,[112,126,140,168,196,210,294,686])]

theorem exact_sixteen : tree_sixteen.check [7] (0) [16,24,28,40,42,70,98] = true := by decide +kernel

def tree_prim16 : Tree :=
  .finish [16,20,24,30,56] [(0,[56,210])]

theorem exact_prim16 : tree_prim16.check [7] (0) [16,20,24,30,56] = true := by decide +kernel

def tree_eighteen : Tree :=
  .finish [18,27,32,48,63,84,112] [(0,[63,84,112])]

theorem exact_eighteen : tree_eighteen.check [7] (0) [18,27,32,45,48,63,80,84,112] = true := by decide +kernel

def tree_twenty : Tree :=
  .finish [20,30,32,42,45,48,70,112] [(100,[42,70,112]),
    (0,[112,126,140,168,210,294,490])]

theorem exact_twenty : tree_twenty.check [7] (0) [20,30,32,42,45,48,50,70,112] = true := by decide +kernel

def tree_only7 : Tree :=
  .finish [14,21,49] [(34,[14,21,49]),
    (100,[35,42,49,56,63]),
    (0,[105,112,126,140,147,168,175,189,196,245,343])]

theorem exact_only7 : tree_only7.check [7] (0) [14,21,35,49] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
