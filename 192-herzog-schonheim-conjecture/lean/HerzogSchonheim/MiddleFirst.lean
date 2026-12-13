module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_m8 : Tree :=
  .split [2,5]
    (.finish [14,16,24] [(0,[14])])
    (.finish [14,21,24,49] [(0,[14,21,49])])

theorem exact_m8 : tree_m8.check [7] (1/2) [14,16,21,24,35,40,49] = true := by decide +kernel

def tree_u8 : Tree :=
  .split [2,5]
    (.finish [14,16,24] [(94,[56,98]),
      (157,[98,112,168]),
      (277,[168,196,224,245,280,294,686]),
      (0,[280,294,336,392,448,490,504,686])])
    (.finish [14,21,24,49] [(74,[49,56]),
      (196,[98,112,147,168,343]),
      (0,[224,245,280,294,336,343,392,441,504])])

theorem exact_u8 : tree_u8.check [49,56] (0) [14,16,21,24,35,40,49] = true := by decide +kernel

def tree_m10 : Tree :=
  .split [2,5]
    (.finish [14,20,30] [(0,[14])])
    (.finish [14,21,30,49] [(0,[14,21,49])])

theorem exact_m10 : tree_m10.check [7] (1/2) [14,20,21,30,35,49,50] = true := by decide +kernel

def tree_u10 : Tree :=
  .split [2,5]
    (.finish [14,20,30] [(0,[70,98])])
    (.finish [14,21,30,49] [(100,[49,70]),
      (0,[140,147,196,210,245,343])])

theorem exact_u10 : tree_u10.check [49,70] (0) [14,20,21,30,35,49,50] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
