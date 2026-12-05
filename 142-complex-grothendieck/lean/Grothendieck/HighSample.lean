import Grothendieck.RadialTable
open Grothendieck
namespace Grothendieck.Radial.HighSample
def grid : ℕ := 2^2500
def entryBox := entry grid 3346 3709 1024 900 48 560
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : fits entryBox grid (2^80) (2^220) (-91385480263129371124) := by decide +kernel

theorem enclosure : (GridBox.mk (-91385480263129371124-1) (-91385480263129371124+2)).Contains (2^80)
    (cell (3346/1024) (3709/1024) 560 48/2^220) := by
  have hh := entry_contains grid 3346 3709 1024 900 48 560 (by decide) (by norm_num) (by norm_num)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    fits_contains (g:=grid) (v:=entryBox) hh (by decide +kernel) (by decide +kernel) checked

end Grothendieck.Radial.HighSample
