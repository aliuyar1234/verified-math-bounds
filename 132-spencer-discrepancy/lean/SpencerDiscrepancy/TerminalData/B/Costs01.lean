import SpencerDiscrepancy.TerminalData.B.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost6 : ((12039990557/2500000000) : ℝ) ≤ regularizer profile (clock*(1/4))/(Real.sqrt clock*(1/4)) := by
  let k : Knot := ⟨673980652225764396751147727621287337440962080019578880000000000000000, 1717768930639215823608965525876557238554203750450058356009730048000000, 1522045376924792241274666309839306536494063412071737767718492059992064⟩
  let c : Step := ⟨570963504692260600378195311782694554904455134733882265148761182906595, ⟨674368889928659422325313135298488539824280606563368960000000000000000, 1718551361538155682849284947804118086917871237261811570354159616000000, 1521751836023750769451443188419873021110556956660193964404971419992064⟩⟩
  have hm : InCell k c Cells.B.Block044.start Cells.B.Block044.steps := mem_of_lookup (i := 104) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift44 hm) (z := clock*(1/4))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost7 : ((43793137811/10000000000) : ℝ) ≤ regularizer profile (clock*(3/8))/(Real.sqrt clock*(3/8)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (326139329881/250000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost8 : ((10488522651/2500000000) : ℝ) ≤ regularizer profile (clock*(7/16))/(Real.sqrt clock*(7/16)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (1409082952341/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost9 : ((41107785437/10000000000) : ℝ) ≤ regularizer profile (clock*(15/32))/(Real.sqrt clock*(15/32)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (1458539423501/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost10 : ((1259601911/312500000) : ℝ) ≤ regularizer profile (clock*(1/2))/(Real.sqrt clock*(1/2)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (1506373039201/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost11 : ((19416019127/5000000000) : ℝ) ≤ regularizer profile (clock*(9/16))/(Real.sqrt clock*(9/16)) := by
  apply lower_of_tail validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootHi (r := (399437471631/250000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  · norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

end SpencerDiscrepancy.TerminalData.B
