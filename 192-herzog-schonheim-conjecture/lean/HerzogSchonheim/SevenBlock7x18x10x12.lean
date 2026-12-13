module

public import HerzogSchonheim.SevenTriangle
public import HerzogSchonheim.SevenBook18
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook12

/-! # Three distinct contacts on a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem block7x18x10x12 : triangles 7 shift7 book18 book10 book12 2 2 2
    (fun _ _ _ _ _ => false) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
