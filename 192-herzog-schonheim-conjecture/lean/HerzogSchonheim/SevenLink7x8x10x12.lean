module

public import HerzogSchonheim.SevenFourth
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook12
public import HerzogSchonheim.SevenBook18

/-! # Forced common point at orders 8, 10 and 12 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem link7x8x10x12 : triangles 7 shift7 book8 book10 book12 2 2 0
    (fourth 7 shift7 book8 book10 book12 book18 2 1 6) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
