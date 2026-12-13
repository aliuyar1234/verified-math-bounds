module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 241 to 288 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_240 : List (ℕ × ℕ) := [(5, 204), (5, 108), (5, 252), (5, 36), (5, 192), (5, 144), (5, 264), (5, 84), (5, 228), (5, 24), (5, 48), (5, 21), (5, 375), (5, 135), (5, 87), (5, 183), (5, 75), (5, 123), (5, 51), (5, 159), (5, 99), (5, 39), (5, 63), (5, 20), (5, 180), (5, 84), (5, 228), (5, 52), (5, 204), (5, 36), (5, 60), (5, 39), (5, 99), (5, 67), (5, 51), (5, 75), (5, 18), (5, 180), (5, 132), (5, 252), (5, 72), (5, 216), (5, 36), (5, 33), (5, 147), (5, 87), (5, 51), (5, 36)]

set_option maxHeartbeats 30000000 in
theorem check_240 : run ((chains orders).drop 240 |>.take 48) fees_240 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
