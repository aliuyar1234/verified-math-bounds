import SpencerDiscrepancy.TerminalData.A.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost36 : ((80679541929/10000000000) : ℝ) ≤ regularizer profile (clock*(1/256))/(Real.sqrt clock*(1/256)) := by
  let k : Knot := ⟨3402772780456411902386569564820080227049184358825984000000000000000, 14348764607846976395964945651802218393423082839236169262547599360000, 922974091402569739662943267190203706460760829711669705183276415582208⟩
  let c : Step := ⟨5924190083495388355534292804561357257216921615268013751590497137965000, ⟨3405333181344640955736747570512194659123713466695680000000000000000, 14358693177189700677815230478137771430584108670535556962399027200000, 922910361810025531576074667697631302265702868241077236849913215582208⟩⟩
  have hm : InCell k c Cells.A.Block018.start Cells.A.Block018.steps := mem_of_lookup (i := 25) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift18 hm) (z := clock*(1/256))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost37 : ((7609874353/1000000000) : ℝ) ≤ regularizer profile (clock*(1/128))/(Real.sqrt clock*(1/128)) := by
  let k : Knot := ⟨6805545560912823804773139129640160454098368717651968000000000000000, 27068202709674510685669739095397099162961596677336636509095198720000, 862765700629502228869269370380883921490174001159713404725702015582208⟩
  let c : Step := ⟨3116611223941958254066559520389718571318965139701952128464267151723125, ⟨6810666362689281911473495141024389318247426933391360000000000000000, 27086764426677112282641618915061435880032199862297476804798054400000, 862698646615157254728115302089508876382234809635146140776082815582208⟩⟩
  have hm : InCell k c Cells.A.Block026.start Cells.A.Block026.steps := mem_of_lookup (i := 1) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift26 hm) (z := clock*(1/128))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost38 : ((17828605711/2500000000) : ℝ) ≤ regularizer profile (clock*(1/64))/(Real.sqrt clock*(1/64)) := by
  let k : Knot := ⟨13611091121825647609546278259280320908196737435303936000000000000000, 50732982211382345871953668504657832025326932450577823930190397440000, 799152771249245590275003247258506160878742248495988545346809215582208⟩
  let c : Step := ⟨1653933087206152753540722056515820786731536463736149129148975792446250, ⟨13621332725378563822946990282048778636494853866782720000000000000000, 50767368287448714926130202714142024128724229477703187849596108800000, 799081602377040300343270169553818798786659288267698100113452415582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 105) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift33 hm) (z := clock*(1/64))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost39 : ((16568154459/2500000000) : ℝ) ≤ regularizer profile (clock*(1/32))/(Real.sqrt clock*(1/32)) := by
  let k : Knot := ⟨27222182243651295219092556518560641816393474870607872000000000000000, 94292808573437007836967141223538508372102564148586639732380794880000, 731236559509656838969900549018556199116454899937205008758418815582208⟩
  let c : Step := ⟨888772196203617355708773045176342372056161905763541555206347663475000, ⟨27242665450757127645893980564097557272989707733565440000000000000000, 94355735616713624574859982015500000490612976511931317011192217600000, 731160071633163506540624922930959488524604900763930972681874815582208⟩⟩
  have hm : InCell k c Cells.A.Block041.start Cells.A.Block041.steps := mem_of_lookup (i := 81) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift41 hm) (z := clock*(1/32))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost40 : ((60899221023/10000000000) : ℝ) ≤ regularizer profile (clock*(1/16))/(Real.sqrt clock*(1/16)) := by
  let k : Knot := ⟨54444364487302590438185113037121283632786949741215744000000000000000, 173295840342786384382319634121064808534375012143041143528761589760000, 657568695291923715894447194191204816678154621403254159393631615582208⟩
  let c : Step := ⟨487210254430200175715246190384044084098994587157967089287765339756875, ⟨54485330901514255291787961128195114545979415467130880000000000000000, 173409014058787049142548688706299899710552936622094415398384435200000, 657484836508027634905508616377960855629055172909426333742738815582208⟩⟩
  have hm : InCell k c Cells.A.Block049.start Cells.A.Block049.steps := mem_of_lookup (i := 57) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift49 hm) (z := clock*(1/16))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem cost41 : ((11014906209/2000000000) : ℝ) ≤ regularizer profile (clock*(1/8))/(Real.sqrt clock*(1/8)) := by
  let k : Knot := ⟨108888728974605180876370226074242567265573899482431488000000000000000, 313444103600151202746709793055232925304014650234666337745523179520000, 575430686954654927850577982706663875320528754347871199170604415582208⟩
  let c : Step := ⟨277353258599386714660806881965233453795822572376408073827341739480625, ⟨108970661803028510583575922256390229091958830934261760000000000000000, 313642173792328576122509701607370281576608584689649445964768870400000, 575335210692551368411444725073915431835504931030746347317702015582208⟩⟩
  have hm : InCell k c Cells.A.Block057.start Cells.A.Block057.steps := mem_of_lookup (i := 33) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validA (WallData.A.lift57 hm) (z := clock*(1/8))
    (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

end SpencerDiscrepancy.TerminalData.A
