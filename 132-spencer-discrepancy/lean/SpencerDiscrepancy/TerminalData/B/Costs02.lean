import SpencerDiscrepancy.TerminalData.B.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost12 : ((37505419519/10000000000) : ℝ) ≤ regularizer profile (clock*(5/8))/(Real.sqrt clock*(5/8)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (421044064391/250000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost13 : ((3630642179/1000000000) : ℝ) ≤ regularizer profile (clock*(11/16))/(Real.sqrt clock*(11/16)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (1766378960811/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost14 : ((1760852957/500000000) : ℝ) ≤ regularizer profile (clock*(3/4))/(Real.sqrt clock*(3/4)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (461230663541/250000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost15 : ((31689513509/10000000000) : ℝ) ≤ regularizer profile (clock*1)/(Real.sqrt clock*1) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (133145823877/62500000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

end SpencerDiscrepancy.TerminalData.B
