module

public import HerzogSchonheim.Steps2520

/-! # Exact prices for antichains 385 to 432 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def fees_384 : List (ℕ × ℕ) := [(5, 41), (5, 149), (5, 89), (5, 29), (5, 53), (5, 25), (5, 89), (5, 57), (5, 41), (5, 65), (5, 23), (5, 137), (5, 77), (5, 41), (5, 41), (5, 53), (5, 17), (5, 33), (5, 29), (5, 45), (5, 15), (5, 83), (5, 47), (5, 35), (5, 59), (5, 31), (5, 47), (5, 23), (5, 35), (5, 15), (5, 131), (5, 71), (5, 35), (5, 33), (5, 47), (5, 23), (5, 39), (5, 23), (5, 41), (5, 29), (5, 13), (5, 45), (5, 29), (5, 21), (0, 35), (5, 19), (5, 51), (5, 35)]

set_option maxHeartbeats 30000000 in
theorem check_384 : run ((chains orders).drop 384 |>.take 48) fees_384 := by
  decide +kernel

end HerzogSchonheim.Exponents.Alt7
