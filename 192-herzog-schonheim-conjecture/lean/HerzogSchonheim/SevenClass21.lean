module

public import HerzogSchonheim.SevenReps

/-! # Certificates for normal extensions of order 21 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem cert21x7x0 : certify 3 [2160,2100,1728,1305,872,436,0] repr21 0x0 := by decide +kernel

theorem cert21x3x0 : certify 7 [2,1,0] repr21 0x0 := by decide +kernel

theorem cert21x3x1 : certify 7 [122,73,0] repr21 0x0 := by decide +kernel


end HerzogSchonheim.Exponents.Alt7
