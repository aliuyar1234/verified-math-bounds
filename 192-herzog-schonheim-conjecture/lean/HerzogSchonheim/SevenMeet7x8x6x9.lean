module

public import HerzogSchonheim.SevenCommon
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook6
public import HerzogSchonheim.SevenBook9

/-! # Forced common point at orders 8, 6 and 9 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem meet7x8x6x9 : triangles 7 shift7 book8 book6 book9 2 1 1
    (coincide shift7 book8 book6 book9) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
