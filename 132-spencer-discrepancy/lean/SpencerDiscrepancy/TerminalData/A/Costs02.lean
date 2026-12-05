import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost12 : ((183542587813/10000000000) : ℝ) ≤ regularizer profile (clock*(1/4294967296))/(Real.sqrt clock*(1/4294967296)) := by
  have hl : ((7482286767/500000000) : ℝ) ≤ Real.log (2509455215460727158505165899694080000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (2509455215460727158505165899694080000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 21 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/4294967296)) = (2509455215460727158505165899694080000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost13 : ((179264458323/10000000000) : ℝ) ≤ regularizer profile (clock*(1/2147483648))/(Real.sqrt clock*(1/2147483648)) := by
  have hl : ((28542852707/2000000000) : ℝ) ≤ Real.log (1254727607730363579252582949847040000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (1254727607730363579252582949847040000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 20 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/2147483648)) = (1254727607730363579252582949847040000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost14 : ((683540347/39062500) : ℝ) ≤ regularizer profile (clock*(1/1073741824))/(Real.sqrt clock*(1/1073741824)) := by
  have hl : ((135782791729/10000000000) : ℝ) ≤ Real.log (627363803865181789626291474923520000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (627363803865181789626291474923520000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 19 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/1073741824)) = (627363803865181789626291474923520000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost15 : ((8535409967/500000000) : ℝ) ≤ regularizer profile (clock*(1/536870912))/(Real.sqrt clock*(1/536870912)) := by
  have hl : ((128851319923/10000000000) : ℝ) ≤ Real.log (313681901932590894813145737461760000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (313681901932590894813145737461760000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 18 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/536870912)) = (313681901932590894813145737461760000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost16 : ((3328601397/200000000) : ℝ) ≤ regularizer profile (clock*(1/268435456))/(Real.sqrt clock*(1/268435456)) := by
  have hl : ((60959924059/5000000000) : ℝ) ≤ Real.log (156840950966295447406572868730880000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (156840950966295447406572868730880000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 17 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/268435456)) = (156840950966295447406572868730880000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost17 : ((81075970179/5000000000) : ℝ) ≤ regularizer profile (clock*(1/134217728))/(Real.sqrt clock*(1/134217728)) := by
  have hl : ((14373547039/1250000000) : ℝ) ≤ Real.log (78420475483147723703286434365440000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (78420475483147723703286434365440000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 16 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/134217728)) = (78420475483147723703286434365440000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
