module

public import HerzogSchonheim.SevenCommon
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook12

/-! # Forced common point at orders 10, 8 and 12 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem meet7x10x8x12 : triangles 7 shift7 book10 book8 book12 2 2 2
    (coincide shift7 book10 book8 book12) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
