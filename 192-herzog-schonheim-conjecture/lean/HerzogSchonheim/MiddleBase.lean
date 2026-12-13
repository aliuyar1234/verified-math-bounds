module

public import HerzogSchonheim.MiddleTree

/-! # Exact packing calculations -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def affRows : List (ℕ × List ℕ) :=
  [(14,[14]),
    (31,[28,42,98]),
    (50,[42,56,70,98]),
    (112,[56,70,84,98,126]),
    (0,[126,140,168,196,210,224,294,686])]

theorem affExact : test true 0 [8] [14] 1 affRows = true := by decide +kernel

def tree_seven : Tree :=
  .finish [7] [(157,[49]),
    (0,[196,245,294,343,441])]

theorem exact_seven : tree_seven.check [49] (0) [7] = true := by decide +kernel

def tree_marked7 : Tree :=
  .finish [7] [(0,[7])]

theorem exact_marked7 : tree_marked7.check [7] (1) [7] = true := by decide +kernel

def tree_eight : Tree :=
  .finish [8,28] [(157,[56,196]),
    (336,[168,196,224,280]),
    (0,[392,448,490,504,560,588,672,840,1372])]

theorem exact_eight : tree_eight.check [56,196,490] (0) [8,28,70] = true := by decide +kernel

def tree_nine : Tree :=
  .finish [9,84] [(0,[63,84])]

theorem exact_nine : tree_nine.check [7] (0) [9,84] = true := by decide +kernel

def tree_ten : Tree :=
  .finish [10,42,45] [(100,[42,70]),
    (0,[126,140,168,210,294,490])]

theorem exact_ten : tree_ten.check [7] (0) [10,42,45] = true := by decide +kernel

end HerzogSchonheim.Exponents.Middle
