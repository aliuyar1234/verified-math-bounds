module

public import HerzogSchonheim.SevenCommon
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook12
public import HerzogSchonheim.SevenBook9

/-! # Forced common point at orders 10, 12 and 9 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem meet7x10x12x9 : triangles 7 shift7 book10 book12 book9 2 1 1
    (coincide shift7 book10 book12 book9) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
