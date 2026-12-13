module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 289 to 336 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_288 : List (ℕ × ℕ) := [(5, 192), (5, 48), (5, 51), (5, 63), (5, 12), (5, 27), (5, 28), (5, 43), (5, 24), (5, 39), (5, 40), (5, 55), (5, 10), (5, 174), (5, 78), (5, 222), (5, 42), (5, 198), (5, 30), (5, 54), (5, 29), (5, 93), (5, 57), (5, 45), (5, 69), (5, 26), (5, 186), (5, 42), (5, 41), (5, 57), (5, 18), (5, 33), (5, 30), (5, 45), (5, 9), (5, 174), (5, 126), (5, 246), (5, 66), (5, 210), (5, 30), (5, 27), (5, 141), (5, 81), (5, 45), (5, 28), (5, 186), (5, 42)]

set_option maxHeartbeats 30000000 in
theorem check_288 : run ((chains orders).drop 288 |>.take 48) fees_288 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
