module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 97 to 144 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_96 : List (ℕ × ℕ) := [(120, 174), (9, 60), (60, 174), (9, 24), (9, 21), (21, 126), (21, 66), (21, 30), (9, 20), (20, 174), (20, 30), (20, 27), (20, 45), (9, 12), (12, 27), (0, 34), (0, 49), (9, 10), (10, 174), (10, 30), (10, 27), (10, 45), (10, 18), (10, 33), (8, 0), (8, 36), (8, 21), (21, 40), (8, 18), (18, 27), (8, 12), (12, 27), (0, 28), (0, 43), (8, 10), (10, 40), (8, 29), (21, 46), (8, 26), (21, 30), (10, 16), (21, 22), (0, 34), (0, 49), (8, 9), (8, 27), (0, 22), (0, 37)]

set_option maxHeartbeats 30000000 in
theorem check_96 : run ((chains orders).drop 96 |>.take 48) fees_96 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
