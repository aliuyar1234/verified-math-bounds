module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook18
public import HerzogSchonheim.SevenBook24

/-! # Separation of orders 18 and 24 along a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart7x18x24 : apart 7 shift7 book18 book24 6 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
