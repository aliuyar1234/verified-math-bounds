module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 433 to 480 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_432 : List (ℕ × ℕ) := [(5, 27), (5, 39), (5, 21), (0, 29), (5, 27), (5, 33), (5, 6), (5, 24), (5, 14), (5, 12), (5, 30), (5, 20), (5, 12), (5, 18), (5, 18), (5, 24), (5, 11), (5, 29), (5, 19), (5, 17), (5, 35), (5, 25), (5, 17), (5, 23), (0, 25), (5, 29), (4, 0), (4, 21), (4, 18), (18, 23), (4, 9), (4, 27), (4, 7), (7, 20), (4, 15), (4, 6), (0, 14), (7, 8), (0, 19), (4, 4), (4, 23), (5, 20), (5, 35), (4, 12), (5, 29), (4, 9), (5, 25), (5, 17)]

set_option maxHeartbeats 30000000 in
theorem check_432 : run ((chains orders).drop 432 |>.take 48) fees_432 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
