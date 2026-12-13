module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook36
public import HerzogSchonheim.SevenBook24

/-! # Separation of orders 36 and 24 along a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart7x24x36 : apart 7 shift7 book36 book24 12 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
