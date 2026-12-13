module

public import HerzogSchonheim.SevenReps

/-! # Certificates for normal extensions of order 10 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem cert10x5x0 : certify 2 [48,45,32,16,0] repr10 0x0 := by decide +kernel

theorem cert10x2x0 : certify 5 [3,0] repr10 0x0 := by decide +kernel


end HerzogSchonheim.Exponents.Alt7
