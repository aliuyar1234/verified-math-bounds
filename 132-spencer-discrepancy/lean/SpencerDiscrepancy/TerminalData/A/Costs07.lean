import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost42 : ((48553530963/10000000000) : ℝ) ≤ regularizer profile (clock*(1/4))/(Real.sqrt clock*(1/4)) := by
  let k : Knot := ⟨217777457949210361752740452148485134531147798964862976000000000000000, 552669074347861507795623794484217987748772273364290210723046359040000, 477739241582167468764496791162770708815317925252592048253382015582208⟩
  let c : Step := ⟨176154956239763334095938126918639340255822532913554661151898688260000, ⟨217941323606057021167151844512780458183917661868523520000000000000000, 552997947119181621561641732139288685636962985223577393305537740800000, 477617962193868795450778848802562040637291585005090461480594815582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 9) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift65 hm) (z := clock*(1/4))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost43 : ((22071873623/5000000000) : ℝ) ≤ regularizer profile (clock*(3/8))/(Real.sqrt clock*(3/8)) := by
  apply lower_of_tail validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootHi (r := (665614076997/500000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  · norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost44 : ((8124253743/2000000000) : ℝ) ≤ regularizer profile (clock*(1/2))/(Real.sqrt clock*(1/2)) := by
  apply lower_of_tail validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootHi (r := (768584933061/500000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  · norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost45 : ((9782925537/2500000000) : ℝ) ≤ regularizer profile (clock*(9/16))/(Real.sqrt clock*(9/16)) := by
  apply lower_of_tail validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootHi (r := (101900928391/62500000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  · norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost46 : ((1511704267/400000000) : ℝ) ≤ regularizer profile (clock*(5/8))/(Real.sqrt clock*(5/8)) := by
  apply lower_of_tail validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootHi (r := (1718608156807/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  · norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost47 : ((18291311843/5000000000) : ℝ) ≤ regularizer profile (clock*(11/16))/(Real.sqrt clock*(11/16)) := by
  apply lower_of_tail validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootHi (r := (1802491441397/1000000000000))
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  · norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
