import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost24 : ((132205033921/10000000000) : ℝ) ≤ regularizer profile (clock*(1/1048576))/(Real.sqrt clock*(1/1048576)) := by
  have hl : ((66468073673/10000000000) : ℝ) ≤ Real.log (612659964712091591431925268480000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (612659964712091591431925268480000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 9 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/1048576)) = (612659964712091591431925268480000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost25 : ((12792690443/1000000000) : ℝ) ≤ regularizer profile (clock*(1/524288))/(Real.sqrt clock*(1/524288)) := by
  have hl : ((59536601867/10000000000) : ℝ) ≤ Real.log (306329982356045795715962634240000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (306329982356045795715962634240000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 8 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/524288)) = (306329982356045795715962634240000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost26 : ((123648774939/10000000000) : ℝ) ≤ regularizer profile (clock*(1/262144))/(Real.sqrt clock*(1/262144)) := by
  have hl : ((26302565031/5000000000) : ℝ) ≤ Real.log (153164991178022897857981317120000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (153164991178022897857981317120000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 7 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/262144)) = (153164991178022897857981317120000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost27 : ((14921330681/1250000000) : ℝ) ≤ regularizer profile (clock*(1/131072))/(Real.sqrt clock*(1/131072)) := by
  have hl : ((2854603641/625000000) : ℝ) ≤ Real.log (76582495589011448928990658560000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (76582495589011448928990658560000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 6 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/131072)) = (76582495589011448928990658560000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost28 : ((115092515957/10000000000) : ℝ) ≤ regularizer profile (clock*(1/65536))/(Real.sqrt clock*(1/65536)) := by
  have hl : ((38742186451/10000000000) : ℝ) ≤ Real.log (38291247794505724464495329280000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (38291247794505724464495329280000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 5 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/65536)) = (38291247794505724464495329280000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost29 : ((55407193233/5000000000) : ℝ) ≤ regularizer profile (clock*(1/32768))/(Real.sqrt clock*(1/32768)) := by
  have hl : ((6362142929/2000000000) : ℝ) ≤ Real.log (19145623897252862232247664640000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (19145623897252862232247664640000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 4 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/32768)) = (19145623897252862232247664640000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
