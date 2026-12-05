import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left128 : conjugate Profile.A validA (757/900) ≤ (10370982904064876704330912366921766447045542767927762759/3245973644138846492960542093468441407127552000000000000) := by
  rw [conjugate_tail validA (v := (757/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right128 : conjugate Profile.A validA (4013/900) ≤ (78004381881857525150242008570724539210110387355648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/94463769435883526832652231516265992703424991183711775167532759712534290148750415553721820979524535996913907085509242357327438294005100854254566622949538130957) := by
  apply (conjugate_log_upper validA (v := (4013/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node128 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/250) ≤ (28783543832217314094574450451865190425003379786550783139406340330647712131212384350600637955995619918008254417136400578487373165503504451092997344123295849682501841353238319898837668509/8105869621729921845917853449490529085396969196352218380769591415878786654383590042211854868639172549751245315451430481848747291815508033700010672292004786268749029322837196800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/250))/(9/10) = (757/900) by norm_num,
    show ((477/200 : ℝ)+(407/250))/(9/10) = (4013/900) by norm_num]
  linarith only [left128,right128]

private theorem left129 : conjugate Profile.A validA (683/900) ≤ (10840281228313780526350145510860666101265466223927762759/2928665784606119094705482496484736434700288000000000000) := by
  rw [conjugate_tail validA (v := (683/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right129 : conjugate Profile.A validA (4087/900) ≤ (189439213141653989650587735100331023795982369292288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/296014503849802120890068412374981632887447300541607011874029227856251001636805311664796719419202797006269147290423616522098623858993590560156050526396306889467) := by
  apply (conjugate_log_upper validA (v := (4087/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node129 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (851/500) ≤ (94270425084484703769268059807578698751360281095166329810897605871351221909336872294802310016441772199088119039342027428236028286326287090063377524779628738094044233709127385716605766379/22917759497026256773009601070645057341298011414303243102136083455023758390421910416646938722969184401137705906695371784979284413746174956883031198368090597279433493761438515200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/500))/(9/10) = (683/900) by norm_num,
    show ((477/200 : ℝ)+(851/500))/(9/10) = (4087/900) by norm_num]
  linarith only [left129,right129]

private theorem left130 : conjugate Profile.A validA (203/300) ≤ (18570738181547921754301114375697152307857782725661351/4287944047739559435879183743023040167936000000000000) := by
  rw [conjugate_tail validA (v := (203/300)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right130 : conjugate Profile.A validA (1387/300) ≤ (28873527380224659297452786938017226611184631808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/58215654851944394583574222731462862316231252926949665163292929855613103538534081708083985818384367340306138685744398510059365595531110556754002542717925147) := by
  apply (conjugate_log_upper validA (v := (1387/300)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node130 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (222/125) ≤ (31758905762375094074649344278105055315018539093326006986298507853120768379860528789184217983884590964325092551323102262522807567720583502331234241653637376070575610571925753729771/6599001851392913861820589974260417662858308229700124717173166052230891521386068093651223561604399302665916982569482438325200078343313818374781573714091081204939253350400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(222/125))/(9/10) = (203/300) by norm_num,
    show ((477/200 : ℝ)+(222/125))/(9/10) = (1387/300) by norm_num]
  linarith only [left130,right130]

private theorem left131 : conjugate Profile.A validA (461/900) ≤ (12248176201060491992407844942677365063925236591927762759/1976742206007936899940303705533621517418496000000000000) := by
  rw [conjugate_tail validA (v := (461/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right131 : conjugate Profile.A validA (4309/900) ≤ (1326074491991577927554114145702317166571876585046016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/4451441879793884001142562391698777541799805778095724216497708098030623788329140888497015204990925174801689100244023754007180540254618959438490516968670148226269) := by
  apply (conjugate_log_upper validA (v := (4309/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node131 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/250) ≤ (1601547619587366849311979841545029137263551120610338482962380910481156479305761706596696652520001227922814381687446943304798751295173953302600276210412057054155930269160412485224240364653/232616274479176709978473946406921210620737344451047825855985863934139824819337463699957681984759311228105100877870015859561487037980412792476945804562569327726166398655581388800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/250))/(9/10) = (461/900) by norm_num,
    show ((477/200 : ℝ)+(481/250))/(9/10) = (4309/900) by norm_num]
  linarith only [left131,right131]

private theorem left132 : conjugate Profile.A validA (313/900) ≤ (13186772849558299636446311230555164372365083503927762759/1342126486942482103430184511566211572563968000000000000) := by
  rw [conjugate_tail validA (v := (313/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right132 : conjugate Profile.A validA (4457/900) ≤ (1326074491991577927554114145702317166571876585046016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/7411010367236551634114588962526527108526138052547708473619019970652877038681937207163321014549440257882789652906097010236869062900583649217675959157934148226269) := by
  apply (conjugate_log_upper validA (v := (4457/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node132 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/125) ≤ (2870586903209465383802128455368550136379352349004648876345335885851071410158582308198349738651240788202010705044351014202949167533773639379387838260721531268102915386558093008696240364653/262942157120777978784906300459401786681895250694494918858242841088815421339527433487740892931332871214233129472585907481852498728204127878206338163159483675913111917539255910400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/125))/(9/10) = (313/900) by norm_num,
    show ((477/200 : ℝ)+(259/125))/(9/10) = (4457/900) by norm_num]
  linarith only [left132,right132]

private theorem left133 : conjugate Profile.A validA (11/60) ≤ (4708456499352035760161592506144321226934976805309254253/235836922625675768973355105866267209236480000000000000) := by
  rw [conjugate_tail validA (v := (11/60)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right133 : conjugate Profile.A validA (307/60) ≤ (1698442787072038782203105114001013330069684224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/15799052547905348043567072893350343504748064193214754105502285501206125739034848533620192228301058155657624132369981250795357458447950499293120414042230891) := by
  apply (conjugate_log_upper validA (v := (307/60)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node133 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/50) ≤ (2185036964712221631425043388767401009814262213666842016595461607541666956614953916676855829879836574800746159686179816857770750528396321876197835287859190048199291085911603765126089/98499085002939750819334664688494126791850932379379382438840402548798765514947834245263675933008721085147696354665976974073069832361713632894121946257508474633391702016000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/50))/(9/10) = (11/60) by norm_num,
    show ((477/200 : ℝ)+(111/50))/(9/10) = (307/60) by norm_num]
  linarith only [left133,right133]

private theorem left134 : conjugate Profile.A validA (91/900) ≤ (2084952546043573014643430094624551905003550553132537537/55743272620614272666429388659299522183168000000000000) := by
  rw [conjugate_tail validA (v := (91/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right134 : conjugate Profile.A validA (4679/900) ≤ (189439213141653989650587735100331023795982369292288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/2272847263754122200338752730842699765281633504278151108541872371731152964743555787962060928385168103851494902520520988770910080462584841862547731777404306889467) := by
  apply (conjugate_log_upper validA (v := (4679/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node134 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1147/500) ≤ (139191988260573570141884786781523438188385444356192186706361834665996799918510373256884656945705365735885808930128625370130701825663903652664992391759533416288290818480706403957229395197/3349284714132107532298704183379203495255621269733626320173146922952376479716424842733277355069194957577913377698645802161686766874439421052961223556389365340894214936015667200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/500))/(9/10) = (91/900) by norm_num,
    show ((477/200 : ℝ)+(1147/500))/(9/10) = (4679/900) by norm_num]
  linarith only [left134,right134]

private theorem left135 : conjugate Profile.A validA (3/50) ≤ (549233962386276407907912119790419006004993170367694917/8575888095479118871758367486046080335872000000000000) := by
  rw [conjugate_tail validA (v := (3/50)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right135 : conjugate Profile.A validA (131/25) ≤ (30805470455962904295407637336704859972304896000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/419697879105462035718384188934606883697151358072482112079279023471693701121162212418759150578329015858989055023523553655674541852498412319849437149676189) := by
  apply (conjugate_log_upper validA (v := (131/25)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node135 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2331/1000) ≤ (6770823621149661177786526760017403644804580775955258234371716374436610035637994875909490747023897550193960011377292266520160712007448524070267405986530487820187256149531311894359/95149220198117190747389437470542334252159897838773649032670014089808206387827122648483321257497392090358670925273961963035277148110730279927462334989860852895160729600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2331/1000))/(9/10) = (3/50) by norm_num,
    show ((477/200 : ℝ)+(2331/1000))/(9/10) = (131/25) by norm_num]
  linarith only [left135,right135]

end SpencerDiscrepancy.WallData.A
