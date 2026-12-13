module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 49 to 96 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_48 : List (ℕ × ℕ) := [(18, 168), (18, 120), (120, 180), (18, 60), (60, 180), (18, 24), (18, 21), (21, 132), (21, 72), (21, 36), (18, 20), (20, 180), (20, 36), (18, 39), (20, 51), (12, 0), (12, 21), (12, 20), (12, 39), (12, 18), (21, 24), (0, 40), (0, 55), (10, 0), (10, 168), (10, 72), (10, 216), (10, 36), (10, 192), (10, 24), (10, 48), (10, 21), (10, 87), (10, 51), (10, 39), (0, 69), (10, 18), (10, 180), (10, 36), (18, 29), (0, 57), (10, 12), (10, 27), (10, 24), (0, 45), (9, 0), (9, 168), (9, 120)]

set_option maxHeartbeats 30000000 in
theorem check_48 : run ((chains orders).drop 48 |>.take 48) fees_48 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
