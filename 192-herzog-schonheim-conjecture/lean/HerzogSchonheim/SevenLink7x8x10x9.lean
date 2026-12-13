module

public import HerzogSchonheim.SevenFourth
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook9
public import HerzogSchonheim.SevenBook12

/-! # Forced common point at orders 8, 10 and 9 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem link7x8x10x9 : triangles 7 shift7 book8 book10 book9 2 1 0
    (fourth 7 shift7 book8 book10 book9 book12 4 2 3) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
