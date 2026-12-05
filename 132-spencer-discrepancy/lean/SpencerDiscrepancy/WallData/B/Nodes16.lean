import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left128 : conjugate Profile.B validB (313/900) ≤ (5248768219772351984013596551803234930325480813358660409/541289236744183587600990529043604622016512000000000000) := by
  rw [conjugate_tail validB (v := (313/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right128 : conjugate Profile.B validB (4457/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/461197925986157319349600898205698839556067284081922567128693491724968953591804803483791778163594043615948406229753677969307079192039429170552185968300751191657) := by
  apply (conjugate_log_upper validB (v := (4457/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node128 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/125) ≤ (105807486966371393957422810661174583643751928195733595199439566058765327821048625404056506709684570534188949289181992323005176992310875205609268690695971643123093483505645586654259265043/9820147353667803763518596251870488682000770325165268768312628803761007321308022262790778991026931737111430443669548536222585263116744120146992704861241261777280428451142041600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/125))/(9/10) = (313/900) by norm_num,
    show ((477/200 : ℝ)+(259/125))/(9/10) = (4457/900) by norm_num]
  linarith only [left128,right128]

private theorem left129 : conjugate Profile.B validB (11/60) ≤ (1873671576725256423053965977933635016407322814052886803/95114722111597755009758719161016786616320000000000000) := by
  rw [conjugate_tail validB (v := (11/60)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right129 : conjugate Profile.B validB (307/60) ≤ (342902039790796181474205094469596872704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1857924913560319067348411128383738413757453333316718300034899162600605139261104648825038906805940726927348706900455230204112471989926819789803976647713) := by
  apply (conjugate_log_upper validB (v := (307/60)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node129 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/50) ≤ (456463135033089567905789619811992368317504936562053839097597632459790445863317450007059232266767950570797367578832473042953102374949526698311596644624316337625365089823006142587/20854434797313574544468764504591200273560087033337235638255517955471517336074041411582874485215548189808904247812578377695152736473247811147232571675546613129674752000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/50))/(9/10) = (11/60) by norm_num,
    show ((477/200 : ℝ)+(111/50))/(9/10) = (307/60) by norm_num]
  linarith only [left129,right129]

private theorem left130 : conjugate Profile.B validB (91/900) ≤ (5807137985377477911736048624799740108670212256558660409/157371631130098103743418971702773228765184000000000000) := by
  rw [conjugate_tail validB (v := (91/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right130 : conjugate Profile.B validB (4679/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/897845092559796982751978424699126592842053827815285540366507586169794233836718638595299243804747136371046736714417805999691587298755759713200287786351951191657) := by
  apply (conjugate_log_upper validB (v := (4679/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node130 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1147/500) ≤ (227889364984673624844922944448478033560361025543677975208621750645595826952202801873864077123480880649608990301803054309407420242644171328286450373780692705630094947146114151489459265043/5558135459500997930761301218362765365077974109964218878997149645651168400984951922267966596153503096393405797894465976975906632292752817213326298330490828164746394140619571200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/500))/(9/10) = (91/900) by norm_num,
    show ((477/200 : ℝ)+(1147/500))/(9/10) = (4679/900) by norm_num]
  linarith only [left130,right130]

private theorem left131 : conjugate Profile.B validB (3/50) ≤ (1966733204326110744341041323433052546131444721252886803/31128454509250174366830126270878221074432000000000000) := by
  rw [conjugate_tail validB (v := (3/50)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right131 : conjugate Profile.B validB (131/25) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/152763543677324415078669496119365888708887855197476746359465026488480475286419994590271263413059489326045907311798653944391981533352523090517662666670804937) := by
  apply (conjugate_log_upper validB (v := (131/25)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node131 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2331/1000) ≤ (39395452943321636493190930149521830151505549977669708020926967763985164990740938749811710044753250712836425138050035136534943110949276142691059060066599482980067871708427411313619763/561176925542726588510196882249021549594749967160001752191315957824828457902459297271354159872767130880696326329940484609869092468472946796306681534478179575765566541004800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2331/1000))/(9/10) = (3/50) by norm_num,
    show ((477/200 : ℝ)+(2331/1000))/(9/10) = (131/25) by norm_num]
  linarith only [left131,right131]

private theorem left132 : conjugate Profile.B validB (71/1800) ≤ (5946730426778759393666661643048866403256395117358660409/61392229726576732779026082367565380452352000000000000) := by
  rw [conjugate_tail validB (v := (71/1800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right132 : conjugate Profile.B validB (9469/1800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1058832332307470964474848676324259751412729823128203546867467238683531124624274414555846018808969225139211350858769183326938251662097025695148513240864751191657) := by
  apply (conjugate_log_upper validB (v := (9469/1800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node132 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (4699/2000) ≤ (275210352589069375167109451965384265979149067056461676825872227790402561705575043870465108534230267706696330486799291999048566111752087205346253739695036152419373712473231292698259265043/2557065594524821811276628504598128428461920389279222805626816970891464601956925426603750284972453376475570884775681991679942507347836128188159138482918412239017250362988953600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(4699/2000))/(9/10) = (71/1800) by norm_num,
    show ((477/200 : ℝ)+(4699/2000))/(9/10) = (9469/1800) by norm_num]
  linarith only [left132,right132]

private theorem left133 : conjugate Profile.B validB (7/240) ≤ (1989998611226324324662810159807906928562475198052886803/15131887608663279206097978048343579688960000000000000) := by
  rw [conjugate_tail validB (v := (7/240)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right133 : conjugate Profile.B validB (253/48) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/165867410155450279287374372315467778635947570464934649141524187409444997988013917976997884835332878655230257962041658042092534880355581151255044579070804937) := by
  apply (conjugate_log_upper validB (v := (253/48)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node133 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1887/800) ≤ (43280697673923301596863162768717706202709056812046179705331535029582622991836419609413283802893518849608602648179467628290832742094902864450910002857508584032795568088294591713619763/296194297366589579276523218595663784746252239406088878190083672680242461933061304088641065769463594673804671017090715164477109739176975337608615610188306229972617068544000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1887/800))/(9/10) = (7/240) by norm_num,
    show ((477/200 : ℝ)+(1887/800))/(9/10) = (253/48) by norm_num]
  linarith only [left133,right133]

private theorem left134 : conjugate Profile.B validB (173/7200) ≤ (5981628537129079764149314897611147976902940832558660409/37397379375696390037927860033763418374144000000000000) := by
  rw [conjugate_tail validB (v := (173/7200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right134 : conjugate Profile.B validB (37987/7200) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1103263562439225317074746348883781700534874082085494012764421165137125094883786615091428453691556242806799595104623264086683833472045268024778457104492951191657) := by
  apply (conjugate_log_upper validB (v := (37987/7200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node134 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (18907/8000) ≤ (288441535941876306332287264865628881691080431534642269307730047303206078941500045096040650264826022956652766823344955291016670408959094858887177143099316388643714553768573078000459265043/1623011931232186941321587472520091435067867440200830475650540047543041934931686681413643852128692431693056826900845404006935771808218933649728484542224181547422737218581299200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(18907/8000))/(9/10) = (173/7200) by norm_num,
    show ((477/200 : ℝ)+(18907/8000))/(9/10) = (37987/7200) by norm_num]
  linarith only [left134,right134]

private theorem left135 : conjugate Profile.B validB (103/4800) ≤ (19376844300498812813041285134967189555050804050998901/108084911490451994329271271773882712064000000000000) := by
  rw [conjugate_tail validB (v := (103/4800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right135 : conjugate Profile.B validB (25337/4800) ≤ (3086118358117165633267845850226371854336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/25805503163602643350334293778704669717021551899058902288499362235526442141571951885325952402906966594050302319407974084413599158528887604276979889829417) := by
  apply (conjugate_log_upper validB (v := (25337/4800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node135 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37851/16000) ≤ (65565546206584279859605870075047528646977258796023855345859716715062348652245573523632558712318615277230414406717487565190768776109233048621959537603923287706141491534836459061/329154597060868640129966458835448633595505768899512241124373744681378623251684688008753909368291337606381305373600681720154594430502619839018076263324325823371673600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37851/16000))/(9/10) = (103/4800) by norm_num,
    show ((477/200 : ℝ)+(37851/16000))/(9/10) = (25337/4800) by norm_num]
  linarith only [left135,right135]

end SpencerDiscrepancy.WallData.B
