module

public import HerzogSchonheim.SevenLines
public import HerzogSchonheim.SevenBook6
public import HerzogSchonheim.SevenBook9

/-! # Separation of orders 6 and 9 along a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem apart7x6x9 : apart 7 shift7 book6 book9 3 := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
