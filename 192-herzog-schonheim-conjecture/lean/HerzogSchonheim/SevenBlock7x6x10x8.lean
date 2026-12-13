module

public import HerzogSchonheim.SevenTriangle
public import HerzogSchonheim.SevenBook6
public import HerzogSchonheim.SevenBook10
public import HerzogSchonheim.SevenBook8

/-! # Three distinct contacts on a line of length 7 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem block7x6x10x8 : triangles 7 shift7 book6 book10 book8 2 2 1
    (fun _ _ _ _ _ => false) := by decide +kernel

end HerzogSchonheim.Exponents.Alt7
