import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left136 : conjugate Profile.A validA (71/1800) ≤ (14946641565491688969018435520326038075689796463927762759/152222013694754359973711022877317925961728000000000000) := by
  rw [conjugate_tail validA (v := (71/1800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right136 : conjugate Profile.A validA (9469/1800) ≤ (189439213141653989650587735100331023795982369292288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/2750213403263984045645106174985029189300032470466087733978910317451757796855417171623862019834679504390748666457023044802279664754948597244108201894686306889467) := by
  apply (conjugate_log_upper validA (v := (9469/1800)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node136 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (4699/2000) ≤ (1207416656637032383515090153795338000244564502622053693953442857004399087450671414132792135155116846462763933777924066587305630507794645416763626765810974539921713497263927712886605766379/11067084106564436243726165591589154523409803211676875417030332035051348980408756671459725845402251482016164173851560041144781757690957425818756040226440398365667339063735091200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(4699/2000))/(9/10) = (71/1800) by norm_num,
    show ((477/200 : ℝ)+(4699/2000))/(9/10) = (9469/1800) by norm_num]
  linarith only [left136,right136]

private theorem left137 : conjugate Profile.A validA (7/240) ≤ (714538278858228664131944745872304787260346995044179179/5359930059674449294848979678778800209920000000000000) := by
  rw [conjugate_tail validA (v := (7/240)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right137 : conjugate Profile.A validA (253/48) ≤ (28873527380224659297452786938017226611184631808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/432698548493321160482519149449956613000238828023903320345562213794258301178799190446254283622658550723329932598986177436966320485554965329304623443717925147) := by
  apply (conjugate_log_upper validA (v := (253/48)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node137 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1887/800) ≤ (9081508614161888822865301332709050264538471164360903709770365923030747766107291307157859059100722480747036360610404756562079867768644518659416287480845040733629525428035159858163359/61310366813366774760569391175196409497501588617473065510476685128818313113097947899035013707618034438051306366218695523308480150521833754442968031639539031410174066688000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1887/800))/(9/10) = (7/240) by norm_num,
    show ((477/200 : ℝ)+(1887/800))/(9/10) = (253/48) by norm_num]
  linarith only [left137,right137]

private theorem left138 : conjugate Profile.A validA (173/7200) ≤ (15034635001288358435647041734814581760856032111927762759/92726790032367972800887348442873243631616000000000000) := by
  rw [conjugate_tail validA (v := (173/7200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right138 : conjugate Profile.A validA (37987/7200) ≤ (1326074491991577927554114145702317166571876585046016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/20190487660844817126074834147449498606293719688726386963274632043869394532500943201953168037128747502929468507329919534629389612600742190624355970343047648226269) := by
  apply (conjugate_log_upper validA (v := (37987/7200)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node138 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (18907/8000) ≤ (51539549063853250327148470815327359393870506100921161179040879573094046765569198089727868092759527486705607385792329124644731411761565786222831833782743265041689155036226580429374221761/286085129921867210390699115912699922053318736380471064024615512016790740143420992801916022286101566856715949826583790542644554126970133306605945268887689432365007236077977600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(18907/8000))/(9/10) = (173/7200) by norm_num,
    show ((477/200 : ℝ)+(18907/8000))/(9/10) = (37987/7200) by norm_num]
  linarith only [left138,right138]

private theorem left139 : conjugate Profile.A validA (103/4800) ≤ (5016433524640378893361714256854224125016801573309254253/27603639807323413868472245345710821081088000000000000) := by
  rw [conjugate_tail validA (v := (103/4800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right139 : conjugate Profile.A validA (25337/4800) ≤ (28873527380224659297452786938017226611184631808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/443123778993886213781159853889963162802150609748921092744759473884947115035892498355073155617143425176500572480354145393836080485975435491530858513967925147) := by
  apply (conjugate_log_upper validA (v := (25337/4800)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node139 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37851/16000) ≤ (65293074210405801624611202944233360991135025098163761379042362193686520102723213143024612890861540165028144054657100475281155997863257830833337279995477263112522844297252311757143513/323355878755479300014055779955825637814858227578856103434003682610365015098212592818739535459126571788903940014518873999599919387582429193626586088933901781720796443443200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37851/16000))/(9/10) = (103/4800) by norm_num,
    show ((477/200 : ℝ)+(37851/16000))/(9/10) = (25337/4800) by norm_num]
  linarith only [left139,right139]

private theorem left140 : conjugate Profile.A validA (581/28800) ≤ (2150947622891075114614884755490959668878227289132537537/11121854873824482286811632833466010435584000000000000) := by
  rw [conjugate_tail validA (v := (581/28800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right140 : conjugate Profile.A validA (152059/28800) ≤ (189439213141653989650587735100331023795982369292288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/2918892997639195977054538229155096871157975756520097955543343830641166412407094085156971380745705380122699768620090216198023185223398431569244877126649431889467) := by
  apply (conjugate_log_upper validA (v := (152059/28800)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node140 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (75739/32000) ≤ (184414472009747275741749419621182545970295819024103789979103102844178835316299906824056463652582154112777800076370745668997279061808231710658395265754613296770907762489182687117104395197/858192573258082911367264306423461945370859452451592818672878753014846445841262365391025340778526095488577035404855900332194058067571280517272718622156440726109375906945433600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(75739/32000))/(9/10) = (581/28800) by norm_num,
    show ((477/200 : ℝ)+(75739/32000))/(9/10) = (152059/28800) by norm_num]
  linarith only [left140,right140]

private theorem left141 : conjugate Profile.A validA (17/900) ≤ (886115655679642054383720223900633117014398666348691927/4287944047739559435879183743023040167936000000000000) := by
  rw [conjugate_tail validA (v := (17/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right141 : conjugate Profile.A validA (4753/900) ≤ (1326074491991577927554114145702317166571876585046016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/20513475215681283934322109402111013525126640627103072934651186450844333237788881730324805093708829407028750791715040562868861275510470163418254843536462148226269) := by
  apply (conjugate_log_upper validA (v := (4753/900)) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])).trans
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node141 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (296/125) ≤ (533920542355071804256589818806382546028724125195630147307867186102349376562209334740221648355459972793565802349372142510419298052108183973398837514393357603864556287646673767978837668509/2325293106657584190229116204737665242035095084245816614919008827875435609977089204650926114085246680069738806731792054197603621130745631914103969679189868441380064288623820800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(296/125))/(9/10) = (17/900) by norm_num,
    show ((477/200 : ℝ)+(296/125))/(9/10) = (4753/900) by norm_num]
  linarith only [left141,right141]

end SpencerDiscrepancy.WallData.A
