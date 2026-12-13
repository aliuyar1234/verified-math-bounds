module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 481 to 516 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_480 : List (ℕ × ℕ) := [(5, 8), (5, 14), (5, 13), (0, 21), (3, 0), (3, 20), (3, 10), (3, 8), (8, 12), (3, 7), (7, 22), (7, 12), (7, 10), (8, 17), (3, 4), (5, 22), (5, 12), (5, 10), (5, 16), (5, 9), (5, 27), (5, 17), (5, 15), (5, 21), (3, 4), (4, 9), (4, 6), (5, 11), (2, 0), (2, 9), (2, 4), (2, 12), (2, 3), (2, 6), (1, 0), (1, 4)]

set_option maxHeartbeats 30000000 in
theorem check_480 : run ((chains orders).drop 480 |>.take 48) fees_480 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
