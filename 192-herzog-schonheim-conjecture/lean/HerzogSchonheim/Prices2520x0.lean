module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 1 to 48 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_0 : List (ℕ × ℕ) := [(0, 0), (360, 0), (168, 0), (168, 360), (120, 0), (120, 168), (72, 0), (72, 168), (72, 120), (120, 216), (60, 0), (60, 168), (60, 72), (60, 216), (36, 0), (36, 168), (36, 120), (120, 192), (36, 60), (60, 192), (24, 0), (24, 36), (21, 0), (21, 360), (21, 120), (21, 72), (21, 168), (21, 60), (21, 108), (21, 36), (21, 144), (21, 84), (21, 24), (21, 48), (20, 0), (20, 168), (20, 72), (20, 216), (20, 36), (20, 192), (20, 24), (20, 48), (20, 21), (20, 87), (21, 52), (20, 39), (0, 75), (18, 0)]

set_option maxHeartbeats 30000000 in
theorem check_0 : run ((chains orders).drop 0 |>.take 48) fees_0 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
