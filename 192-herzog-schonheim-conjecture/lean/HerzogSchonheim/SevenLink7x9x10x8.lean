module

public import HerzogSchonheim.SevenFourth
public import HerzogSchonheim.SevenBook9
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook12

/-! # Forced common point at orders 9, 10 and 8 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem link7x9x10x8 : triangles 7 shift7 book9 book10 book8 1 1 1
    (fourth 7 shift7 book9 book10 book8 book12 3 2 4) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
