module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 337 to 384 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_336 : List (ℕ × ℕ) := [(5, 45), (5, 57), (5, 18), (5, 33), (5, 34), (5, 49), (5, 18), (5, 180), (5, 36), (5, 35), (5, 51), (5, 24), (5, 39), (5, 8), (5, 40), (5, 27), (5, 55), (5, 24), (5, 39), (5, 16), (5, 31), (5, 28), (0, 45), (5, 14), (5, 46), (5, 33), (5, 61), (5, 30), (5, 45), (5, 22), (5, 37), (5, 34), (5, 49), (5, 16), (5, 33), (5, 22), (0, 39), (5, 22), (5, 39), (5, 28), (5, 43), (5, 7), (5, 365), (5, 125), (5, 77), (5, 173), (5, 65), (5, 113)]

set_option maxHeartbeats 30000000 in
theorem check_336 : run ((chains orders).drop 336 |>.take 48) fees_336 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
