module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 193 to 240 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_192 : List (ℕ × ℕ) := [(7, 18), (10, 35), (10, 23), (7, 8), (7, 40), (7, 24), (7, 16), (0, 33), (7, 14), (0, 51), (0, 35), (0, 27), (0, 39), (7, 16), (0, 27), (8, 23), (0, 33), (6, 0), (6, 20), (6, 10), (6, 9), (0, 30), (0, 20), (6, 8), (8, 14), (0, 18), (0, 24), (6, 7), (7, 24), (7, 14), (6, 15), (0, 35), (0, 25), (7, 12), (0, 23), (0, 23), (0, 29), (5, 0), (5, 360), (5, 168), (5, 480), (5, 120), (5, 240), (5, 72), (5, 216), (5, 168), (5, 288), (5, 60)]

set_option maxHeartbeats 30000000 in
theorem check_192 : run ((chains orders).drop 192 |>.take 48) fees_192 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
