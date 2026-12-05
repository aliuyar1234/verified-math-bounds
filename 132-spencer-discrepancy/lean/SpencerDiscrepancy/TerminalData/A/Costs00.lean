import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost0 : ((204933235269/10000000000) : ℝ) ≤ regularizer profile (clock*(1/137438953472))/(Real.sqrt clock*(1/137438953472)) := by
  have hl : ((5759471699/312500000) : ℝ) ≤ Real.log (80302566894743269072165308790210560000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (80302566894743269072165308790210560000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 26 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/137438953472)) = (80302566894743269072165308790210560000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost1 : ((204206274109/10000000000) : ℝ) ≤ regularizer profile (clock*(9/1099511627776))/(Real.sqrt clock*(9/1099511627776)) := by
  have hl : ((45781316003/2500000000) : ℝ) ≤ Real.log (71380059461994016953035830035742720000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (71380059461994016953035830035742720000000000/795330687137621807708733715264845121)) (m := (1063645772069603457347092480000000000/795330687137621807708733715264845121)) 26 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(9/1099511627776)) = (71380059461994016953035830035742720000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost2 : ((25444498149/1250000000) : ℝ) ≤ regularizer profile (clock*(5/549755813888))/(Real.sqrt clock*(5/549755813888)) := by
  have hl : ((36414331771/2000000000) : ℝ) ≤ Real.log (64242053515794615257732247032168448000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (64242053515794615257732247032168448000000000/795330687137621807708733715264845121)) (m := (957281194862643111612383232000000000/795330687137621807708733715264845121)) 26 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(5/549755813888)) = (64242053515794615257732247032168448000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost3 : ((202430689943/10000000000) : ℝ) ≤ regularizer profile (clock*(3/274877906944))/(Real.sqrt clock*(3/274877906944)) := by
  have hl : ((180248443287/10000000000) : ℝ) ≤ Real.log (53535044596495512714776872526807040000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (53535044596495512714776872526807040000000000/795330687137621807708733715264845121)) (m := (797734329052202593010319360000000000/795330687137621807708733715264845121)) 26 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(3/274877906944)) = (53535044596495512714776872526807040000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost4 : ((100327552889/5000000000) : ℝ) ≤ regularizer profile (clock*(1/68719476736))/(Real.sqrt clock*(1/68719476736)) := by
  have hl : ((177371622563/10000000000) : ℝ) ≤ Real.log (40151283447371634536082654395105280000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (40151283447371634536082654395105280000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 25 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/68719476736)) = (40151283447371634536082654395105280000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost5 : ((199277855701/10000000000) : ℝ) ≤ regularizer profile (clock*(5/274877906944))/(Real.sqrt clock*(5/274877906944)) := by
  have hl : ((175140187049/10000000000) : ℝ) ≤ Real.log (32121026757897307628866123516084224000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (32121026757897307628866123516084224000000000/795330687137621807708733715264845121)) (m := (957281194862643111612383232000000000/795330687137621807708733715264845121)) 25 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(5/274877906944)) = (32121026757897307628866123516084224000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
