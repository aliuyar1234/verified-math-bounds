import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost6 : ((49538140113/2500000000) : ℝ) ≤ regularizer profile (clock*(3/137438953472))/(Real.sqrt clock*(3/137438953472)) := by
  have hl : ((173316971481/10000000000) : ℝ) ≤ Real.log (26767522298247756357388436263403520000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (26767522298247756357388436263403520000000000/795330687137621807708733715264845121)) (m := (797734329052202593010319360000000000/795330687137621807708733715264845121)) 25 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(3/137438953472)) = (26767522298247756357388436263403520000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost7 : ((196376976287/10000000000) : ℝ) ≤ regularizer profile (clock*(1/34359738368))/(Real.sqrt clock*(1/34359738368)) := by
  have hl : ((170440150757/10000000000) : ℝ) ≤ Real.log (20075641723685817268041327197552640000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (20075641723685817268041327197552640000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 24 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/34359738368)) = (20075641723685817268041327197552640000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost8 : ((193874430961/10000000000) : ℝ) ≤ regularizer profile (clock*(3/68719476736))/(Real.sqrt clock*(3/68719476736)) := by
  have hl : ((41596374919/2500000000) : ℝ) ≤ Real.log (13383761149123878178694218131701760000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (13383761149123878178694218131701760000000000/795330687137621807708733715264845121)) (m := (797734329052202593010319360000000000/795330687137621807708733715264845121)) 24 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(3/68719476736)) = (13383761149123878178694218131701760000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost9 : ((38419769359/2000000000) : ℝ) ≤ regularizer profile (clock*(1/17179869184))/(Real.sqrt clock*(1/17179869184)) := by
  have hl : ((163508678951/10000000000) : ℝ) ≤ Real.log (10037820861842908634020663598776320000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (10037820861842908634020663598776320000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 23 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/17179869184)) = (10037820861842908634020663598776320000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost10 : ((18959630147/1000000000) : ℝ) ≤ regularizer profile (clock*(3/34359738368))/(Real.sqrt clock*(3/34359738368)) := by
  have hl : ((15945402787/1000000000) : ℝ) ≤ Real.log (6691880574561939089347109065850880000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (6691880574561939089347109065850880000000000/795330687137621807708733715264845121)) (m := (797734329052202593010319360000000000/795330687137621807708733715264845121)) 23 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(3/34359738368)) = (6691880574561939089347109065850880000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost11 : ((37564143461/2000000000) : ℝ) ≤ regularizer profile (clock*(1/8589934592))/(Real.sqrt clock*(1/8589934592)) := by
  have hl : ((78288603573/5000000000) : ℝ) ≤ Real.log (5018910430921454317010331799388160000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (5018910430921454317010331799388160000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 22 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/8589934592)) = (5018910430921454317010331799388160000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
