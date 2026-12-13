module

public import HerzogSchonheim.SevenTriangle
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook9

/-! # Three distinct contacts on a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem block7x10x8x9 : triangles 7 shift7 book10 book8 book9 2 1 1
    (fun _ _ _ _ _ => false) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
