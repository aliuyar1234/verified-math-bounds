import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost30 : ((4261450279/400000000) : ℝ) ≤ regularizer profile (clock*(1/16384))/(Real.sqrt clock*(1/16384)) := by
  have hl : ((24879242839/10000000000) : ℝ) ≤ Real.log (9572811948626431116123832320000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (9572811948626431116123832320000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 3 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/16384)) = (9572811948626431116123832320000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost31 : ((25564531871/2500000000) : ℝ) ≤ regularizer profile (clock*(1/8192))/(Real.sqrt clock*(1/8192)) := by
  have hl : ((8973885517/5000000000) : ℝ) ≤ Real.log (4786405974313215558061916160000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (4786405974313215558061916160000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 2 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/8192)) = (4786405974313215558061916160000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost32 : ((97979997993/10000000000) : ℝ) ≤ regularizer profile (clock*(1/4096))/(Real.sqrt clock*(1/4096)) := by
  have hl : ((2754074807/2500000000) : ℝ) ≤ Real.log (2393202987156607779030958080000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (2393202987156607779030958080000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 1 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/4096)) = (2393202987156607779030958080000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost33 : ((46850934251/5000000000) : ℝ) ≤ regularizer profile (clock*(1/2048))/(Real.sqrt clock*(1/2048)) := by
  have hl : ((4084827423/10000000000) : ℝ) ≤ Real.log (1196601493578303889515479040000000000/795330687137621807708733715264845121) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) (m := (1196601493578303889515479040000000000/795330687137621807708733715264845121)) 0 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/2048)) = (1196601493578303889515479040000000000/795330687137621807708733715264845121) := by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validA (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]))
  norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost34 : ((89422504863/10000000000) : ℝ) ≤ regularizer profile (clock*(1/1024))/(Real.sqrt clock*(1/1024)) := by
  let k : Knot := ⟨850693195114102975596642391205020056762296089706496000000000000000, 3975912054434485462912177092550067428516677605016998795636899840000, 1035465079373697177436204394525839073103181538509905558953209215582208⟩
  let c : Step := ⟨21799654416130062739014477378000558800762189972886289964738016054715000, ⟨851333295336160238934186892628048664780928366673920000000000000000, 3978696734640435528979537321931094381156079824576829400599756800000, 1035406451819805253231404850494202146966552842811148444504108415582208⟩⟩
  have hm : InCell k c Cells.A.Block002.start Cells.A.Block002.steps := mem_of_lookup (i := 73) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift2 hm) (z := clock*(1/1024))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost35 : ((85103778363/10000000000) : ℝ) ≤ regularizer profile (clock*(1/512))/(Real.sqrt clock*(1/512)) := by
  let k : Knot := ⟨1701386390228205951193284782410040113524592179412992000000000000000, 7567793446936020114216132735388912153247245516348073751273799680000, 980390923708281050020971108568584132988685001172035550816710015582208⟩
  let c : Step := ⟨11334592957619345089121567036941756225393662906457719777522097558543750, ⟨1702666590672320477868373785256097329561856733347840000000000000000, 7573066570396822335484561596833446907701961792387002289199513600000, 980329957653794043146534042936753674901874310009321418631622015582208⟩⟩
  have hm : InCell k c Cells.A.Block010.start Cells.A.Block010.steps := mem_of_lookup (i := 49) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift10 hm) (z := clock*(1/512))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
