module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook18
public import HerzogSchonheim.SevenBook12

/-! # Separation of orders 18 and 12 along a line of length 5 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart5x12x18 : apart 5 shift5 book18 book12 6 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
