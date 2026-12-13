module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook12

/-! # Separation of orders 8 and 12 along a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart7x8x12 : apart 7 shift7 book8 book12 4 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
