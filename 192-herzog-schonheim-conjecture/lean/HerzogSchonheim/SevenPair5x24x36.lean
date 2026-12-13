module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook36
public import HerzogSchonheim.SevenBook24

/-! # Separation of orders 36 and 24 along a line of length 5 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart5x24x36 : apart 5 shift5 book36 book24 12 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
