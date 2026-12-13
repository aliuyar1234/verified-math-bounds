module

public import HerzogSchonheim.SevenTriangle
public import HerzogSchonheim.SevenBook9
public import HerzogSchonheim.SevenBook12
public import HerzogSchonheim.SevenBook8

/-! # Three distinct contacts on a line of length 5 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem block5x9x12x8 : triangles 5 shift5 book9 book12 book8 3 0 4
    (fun _ _ _ _ _ => false) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
