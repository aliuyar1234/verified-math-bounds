module

public import HerzogSchonheim.SevenReps

/-! # Certificates for normal extensions of order 20 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem cert20x10x0 : certify 2 [59,48,45,43,32,27,16,14,11,0] repr20 0x0 := by decide +kernel

theorem cert20x4x0 : certify 5 [11,8,3,0] repr20 0x0 := by decide +kernel

theorem cert20x4x1 : certify 5 [63,60,3,0] repr20 0x0 := by decide +kernel

theorem cert20x4x2 : certify 5 [71,68,3,0] repr20 0x0 := by decide +kernel


end HerzogSchonheim.Exponents.Alt7
