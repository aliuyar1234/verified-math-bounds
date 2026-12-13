module

public import HerzogSchonheim.SevenTriangle
public import HerzogSchonheim.SevenBook8
public import HerzogSchonheim.SevenBook6
public import HerzogSchonheim.SevenBook5

/-! # Three distinct contacts on a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem block7x8x6x5 : triangles 7 shift7 book8 book6 book5 2 1 1
    (fun _ _ _ _ _ => false) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
