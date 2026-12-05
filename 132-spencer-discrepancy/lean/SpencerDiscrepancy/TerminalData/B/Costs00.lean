import SpencerDiscrepancy.TerminalData.B.Parameters

/-! Lower regularizer prices at rational probability endpoints. -/

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem cost0 : ((80643699831/10000000000) : ℝ) ≤ regularizer profile (clock*(1/256))/(Real.sqrt clock*(1/256)) := by
  have hl : ((28259137/200000000) : ℝ) ≤ Real.log (1412917612972344386519040000000000000/1226741062566009092106850601525543933) := le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) (LogBounds.scaled (x := (1412917612972344386519040000000000000/1226741062566009092106850601525543933)) (m := (1412917612972344386519040000000000000/1226741062566009092106850601525543933)) 0 (by norm_num) (by norm_num)).1
  have harg : a profile/(clock*(1/256)) = (1412917612972344386519040000000000000/1226741062566009092106850601525543933) := by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log validB (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num) rootLo hl (by norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]))
  norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost1 : ((15170227171/2000000000) : ℝ) ≤ regularizer profile (clock*(1/128))/(Real.sqrt clock*(1/128)) := by
  let k : Knot := ⟨21061895382055137398473366488165229295030065000611840000000000000000, 84542882836747544717599198602870805394163062500417187625304064000000, 2753083236856478304103026236649825615275929710700668131595458459992064⟩
  let c : Step := ⟨10277520102123552767186379424216874109413985428937014145768907819276230, ⟨21074027810270606947666035478077766869508768955105280000000000000000, 84587112803542137736901543921001244148519257562437289653567488000000, 2752918117255660120624746239549239227580269066309876910060410779992064⟩⟩
  have hm : InCell k c Cells.B.Block005.start Cells.B.Block005.steps := mem_of_lookup (i := 96) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift5 hm) (z := clock*(1/128))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost2 : ((70957824237/10000000000) : ℝ) ≤ regularizer profile (clock*(1/64))/(Real.sqrt clock*(1/64)) := by
  let k : Knot := ⟨42123790764110274796946732976330458590060130001223680000000000000000, 158178098683148589480155005589971977904731480455201381970608128000000, 2548653556209566562578873747138423830323075197029718925848811419992064⟩
  let c : Step := ⟨5444398347721398178042712829433290234738305600631134944819689993142500, ⟨42148055620541213895332070956155533739017537910210560000000000000000, 158259989686152594689254521466184516563916090904005643627134976000000, 2548478615781732188926601448965668969931304119728946195542251419992064⟩⟩
  have hm : InCell k c Cells.B.Block013.start Cells.B.Block013.steps := mem_of_lookup (i := 72) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift13 hm) (z := clock*(1/64))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost3 : ((16465775907/2500000000) : ℝ) ≤ regularizer profile (clock*(1/32))/(Real.sqrt clock*(1/32)) := by
  let k : Knot := ⟨84247581528220549593893465952660917180120260002447360000000000000000, 293643093697380347530624904810948282929291767149921483941216256000000, 2330767242167250806953943270706814235788068453179297345500026779992064⟩
  let c : Step := ⟨2920685342380732051424694738999299493654958524965843393464065511115385, ⟨84296111241082427790664141912311067478035075820421120000000000000000, 293792872965786354865801119003256088155257618759454169814269952000000, 2330579546149901337438560541585113162456472329962806616831498139992064⟩⟩
  have hm : InCell k c Cells.B.Block021.start Cells.B.Block021.steps := mem_of_lookup (i := 48) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift21 hm) (z := clock*(1/32))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost4 : ((30234960011/5000000000) : ℝ) ≤ regularizer profile (clock*(1/16))/(Real.sqrt clock*(1/16)) := by
  let k : Knot := ⟨168495163056441099187786931905321834360240520004894720000000000000000, 539199099863192807134428963280879346795155077621764421962432512000000, 2094861326006456623685256019840784019412981248556311626838906779992064⟩
  let c : Step := ⟨1597809610575313117627758069389965599591958569977427823773115189532685, ⟨168592222482164855581328283824622134956070151640842240000000000000000, 539468336572152135875226881158206360906311059000880543148539904000000, 2094655961535292308386829643975934052481817910589213696070195099992064⟩⟩
  have hm : InCell k c Cells.B.Block029.start Cells.B.Block029.steps := mem_of_lookup (i := 24) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift29 hm) (z := clock*(1/16))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem cost5 : ((54649428481/10000000000) : ℝ) ≤ regularizer profile (clock*(1/8))/(Real.sqrt clock*(1/8)) := by
  let k : Knot := ⟨336990326112882198375573863810643668720481040009789440000000000000000, 974604967002762535123720132315385542109342452825697481364865024000000, 1832494342029542577826272109474138129097254232838503659506964379992064⟩
  let c : Step := ⟨906684701819744130768665104813929821289228100254892220349866147958270, ⟨337184444964329711162656567649244269912140303281684480000000000000000, 975075993458997082673609473630179783827671317618778205017079808000000, 1832261271927736214908376298600016856739588914702604286468495259992064⟩⟩
  have hm : InCell k c Cells.B.Block037.start Cells.B.Block037.steps := mem_of_lookup (i := 0) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell validB (WallData.B.lift37 hm) (z := clock*(1/8))
    (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).1]
  norm_num [cellValue,clock,profile,k,c,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

end SpencerDiscrepancy.TerminalData.B
