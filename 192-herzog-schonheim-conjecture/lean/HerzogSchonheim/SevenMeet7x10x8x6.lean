module

public import HerzogSchonheim.SevenCommon
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook6

/-! # Forced common point at orders 10, 8 and 6 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem meet7x10x8x6 : triangles 7 shift7 book10 book8 book6 2 1 1
    (coincide shift7 book10 book8 book6) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
