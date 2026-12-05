import SpencerDiscrepancy.Terminal
import SpencerDiscrepancy.LogBounds
import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.MomentData.B

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

noncomputable def clock : ℝ := (160854389/45045000)
noncomputable def residual : ℝ := (1407/250)
noncomputable def offset : ℝ := (229284751/312500000)
noncomputable abbrev profile := Profile.B

theorem rootLo : ((1889701300939/1000000000000) : ℝ) ≤ Real.sqrt clock := by
  apply Real.le_sqrt_of_sq_le
  norm_num [clock]

theorem rootHi : Real.sqrt clock ≤ ((94485065047/50000000000) : ℝ) := by
  apply (Real.sqrt_le_iff).mpr
  norm_num [clock]

theorem offset_bound : V profile/Real.sqrt ((1902/125)-1)-(-7/1000) ≤ offset := by
  have hr : ((3770411118167/1000000000000) : ℝ) ≤ Real.sqrt ((1902/125)-1) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hv : V profile = (137/50) := by norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  rw [hv]
  have h := div_le_div_of_nonneg_left (show 0 ≤ ((137/50) : ℝ) by norm_num)
    (show (0 : ℝ) < (3770411118167/1000000000000) by norm_num) hr
  norm_num [offset] at *
  linarith

end SpencerDiscrepancy.TerminalData.B
