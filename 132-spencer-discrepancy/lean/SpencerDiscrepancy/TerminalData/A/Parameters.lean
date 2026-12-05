import SpencerDiscrepancy.Terminal
import SpencerDiscrepancy.LogBounds
import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.MomentData.A

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

noncomputable def clock : ℝ := (70083509/19144125)
noncomputable def residual : ℝ := (1171/200)
noncomputable def offset : ℝ := (5353252479/10000000000)
noncomputable abbrev profile := Profile.A

theorem rootLo : ((382666244461/200000000000) : ℝ) ≤ Real.sqrt clock := by
  apply Real.le_sqrt_of_sq_le
  norm_num [clock]

theorem rootHi : Real.sqrt clock ≤ ((956665611153/500000000000) : ℝ) := by
  apply (Real.sqrt_le_iff).mpr
  norm_num [clock]

theorem offset_bound : V profile/Real.sqrt ((18161/1000)-1)-(213/1000) ≤ offset := by
  have hr : ((207129186741/50000000000) : ℝ) ≤ Real.sqrt ((18161/1000)-1) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hv : V profile = (31/10) := by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [hv]
  have h := div_le_div_of_nonneg_left (show 0 ≤ ((31/10) : ℝ) by norm_num)
    (show (0 : ℝ) < (207129186741/50000000000) by norm_num) hr
  norm_num [offset] at *
  linarith

end SpencerDiscrepancy.TerminalData.A
