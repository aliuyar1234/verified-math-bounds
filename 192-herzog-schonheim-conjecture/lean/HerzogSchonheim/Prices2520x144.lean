module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 145 to 192 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_144 : List (ℕ × ℕ) := [(8, 18), (8, 35), (0, 28), (0, 43), (7, 0), (7, 360), (7, 120), (7, 72), (7, 168), (7, 60), (7, 108), (7, 36), (7, 144), (7, 84), (7, 24), (7, 48), (7, 20), (7, 84), (7, 52), (7, 36), (0, 65), (7, 18), (7, 132), (7, 72), (7, 36), (7, 36), (20, 41), (7, 12), (7, 28), (7, 24), (0, 45), (7, 10), (7, 78), (7, 42), (7, 30), (0, 59), (7, 26), (0, 47), (7, 18), (0, 35), (7, 9), (7, 126), (7, 66), (7, 30), (7, 28), (20, 35), (7, 18), (0, 39)]

set_option maxHeartbeats 30000000 in
theorem check_144 : run ((chains orders).drop 144 |>.take 48) fees_144 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
