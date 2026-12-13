module

public import HerzogSchonheim.SevenReps

/-! # Certificates for normal extensions of order 18 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem cert18x9x0 : certify 2 [122,121,120,74,73,72,2,1,0] repr18 0x0 := by decide +kernel

theorem cert18x6x0 : certify 3 [14,13,12,2,1,0] repr18 0x0 := by decide +kernel

theorem cert18x6x1 : certify 3 [374,373,372,2,1,0] repr18 0x0 := by decide +kernel

theorem cert18x6x2 : certify 3 [134,122,73,61,12,0] repr18 0x0 := by decide +kernel


end HerzogSchonheim.Exponents.Alt7
