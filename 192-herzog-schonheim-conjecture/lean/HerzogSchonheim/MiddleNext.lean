module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tree_m12 : Tree :=
  .split [7]
    (.finish [14,21,49] [(0,[14,21,49])])
    (.finish [14,21,24,36] [(0,[14,21])])

theorem exact_m12 : tree_m12.check [7] (1/2) [14,21,24,35,36,49,60] = true := by decide +kernel

def tree_u12 : Tree :=
  .split [2,3]
    (.finish [14,21,24,36] [(108,[84,98,147]),
      (255,[147,168,196,252,686]),
      (0,[294,336,392,420,441,490,504,686,756,1029])])
    (.finish [14,21,49,60] [(0,[49,84])])

theorem exact_u12 : tree_u12.check [49,84] (0) [14,21,24,35,36,49,60] = true := by decide +kernel

def tree_m18 : Tree :=
  .split [7]
    (.finish [14,21,49] [(0,[14,21,49])])
    (.finish [14,18,21] [(0,[14,21])])

theorem exact_m18 : tree_m18.check [7] (1/2) [14,18,21,35,49] = true := by decide +kernel

def tree_u18 : Tree :=
  .split [2,3]
    (.finish [14,18,21] [(157,[98,126,147]),
      (392,[196,252,294,378,441,686,1029]),
      (0,[441,490,504,588,630,686,735,756,784,1029,1134])])
    (.finish [14,21,49,90] [(0,[49,126])])

theorem exact_u18 : tree_u18.check [49,126] (0) [14,18,21,35,49] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
