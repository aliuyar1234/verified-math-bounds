import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left120 : conjugate Profile.B validB (217/225) ≤ (3852843805759537164707466369311971984463652205358660409/1501083250779397297244919422395683105144832000000000000) := by
  rw [conjugate_tail validB (v := (217/225)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right120 : conjugate Profile.B validB (1951/450) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/85464673485447310592636105785495320883702810695262736711641077311373265526895408626602860108942354789820907563345917533005695820219336509945531423172751191657) := by
  apply (conjugate_log_upper validB (v := (1951/450)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node120 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1517/1000) ≤ (14400903166227178661213119436319899703686722028298945330920818468087707908637225328874178755040210426651530623266271446233731939879476592817686946921198157821585008080474174566259265043/5046527966293688558651473156561886726439192334088127441495607451093606448664742690990876902299987419226012645738766783119114021114628853882756946366000322375937728627448217600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1517/1000))/(9/10) = (217/225) by norm_num,
    show ((477/200 : ℝ)+(1517/1000))/(9/10) = (1951/450) by norm_num]
  linarith only [left120,right120]

private theorem left121 : conjugate Profile.B validB (1699/1800) ≤ (3899374619559964325351004042061680749325713158958660409/1469090116978223506923455125950613822373888000000000000) := by
  rw [conjugate_tail validB (v := (1699/1800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right121 : conjugate Profile.B validB (7841/1800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/90415997500865395468983934952482686465288503748182288173260741954909280351669903661679957638582154344215309557826419627315639362879660553247979908010351191657) := by
  apply (conjugate_log_upper validB (v := (7841/1800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node121 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (3071/2000) ≤ (15418400979867681301567020714132240639604311195116285444639904810611793980632702092261225420307723789575229306284792435109042772383069586649586949241937013590430766525913221635859265043/5225104523495468706126277025880759720303594766033807107302895065350022047933587009181848936407715840751240003765395560459995534666575859795294986508579867699877450194904678400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(3071/2000))/(9/10) = (1699/1800) by norm_num,
    show ((477/200 : ℝ)+(3071/2000))/(9/10) = (7841/1800) by norm_num]
  linarith only [left121,right121]

private theorem left122 : conjugate Profile.B validB (277/300) ≤ (1315301811120130495331513904937129838062591370852886803/479032327725683238867330276501848179867648000000000000) := by
  rw [conjugate_tail validB (v := (277/300)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right122 : conjugate Profile.B validB (1313/300) ≤ (3086118358117165633267845850226371854336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/2222098417065989435357759087353753842120063531896186082557682457199234937056567272131645892079899459427183237637272068986539344714914421336834189829417) := by
  apply (conjugate_log_upper validB (v := (1313/300)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node122 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (777/500) ≤ (383431983757618160789574317558163848353084577651596843946769401407261381656251825290847302893072953990206720542599818693970843047829931720399960977536949315315670061293455283283/125617641499767210171170423811862734213493861876257293762700777615722769083518541825355199577430425159409191939140823331700776348688275639879662923523858047263257395200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/500))/(9/10) = (277/300) by norm_num,
    show ((477/200 : ℝ)+(777/500))/(9/10) = (1313/300) by norm_num]
  linarith only [left122,right122]

private theorem left123 : conjugate Profile.B validB (397/450) ≤ (4038967060961245807281617060310807043911896019758660409/1373110715574702135959062236615405974061056000000000000) := by
  rw [conjugate_tail validB (v := (397/450)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right123 : conjugate Profile.B validB (994/225) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/107057557979605573028663578816162683395203345523664846282694234772206662516250331249922156514687109024462717278737866479173061967296286908831645362523151191657) := by
  apply (conjugate_log_upper validB (v := (994/225)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node123 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1591/1000) ≤ (385863319304841613482508466269916264570069065803457419558701199282066174517746169589049262558609734118794593802468986596285135027823775361536197787939359676170876497416946180503250307/118012517905283257923758726829508646205718304351561482577149764192392283733665431493943011445330563334416977195009153109635871455464357610427750338773401240197369636270899200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1591/1000))/(9/10) = (397/450) by norm_num,
    show ((477/200 : ℝ)+(1591/1000))/(9/10) = (994/225) by norm_num]
  linarith only [left123,right123]

private theorem left124 : conjugate Profile.B validB (757/900) ≤ (4132028688562100128568692405810224573636017926958660409/1309124447972354555316133643725267408519168000000000000) := by
  rw [conjugate_tail validB (v := (757/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right124 : conjugate Profile.B validB (4013/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/119819417008506486854793583143803355270530158115706498421044337105058327775619246132513181153628102002717502426594435566170941629473136333951022332198351191657) := by
  apply (conjugate_log_upper validB (v := (4013/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node124 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/250) ≤ (21647204348686299706466108309827376527241958572185296937541359659132682477294817865617427424443427105021186171620041811922937070914898603549501036047827683487811825031108456983859265043/6170344372067204965414443073759509755653396870900456749688901256469422683761302389520971481211824924399290800286012603631056040409521211685613254334121762104512301232186982400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/250))/(9/10) = (757/900) by norm_num,
    show ((477/200 : ℝ)+(407/250))/(9/10) = (4013/900) by norm_num]
  linarith only [left124,right124]

private theorem left125 : conjugate Profile.B validB (683/900) ≤ (4318151943763808771142843096809059633084261741358660409/1181151912767659394030276457944990277435392000000000000) := by
  rw [conjugate_tail validB (v := (683/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right125 : conjugate Profile.B validB (4087/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/150081474655027543986441787857110694789715192688951250759632213015116001233179010075310697464038718226397787569737031824598552579914463635542416271548751191657) := by
  apply (conjugate_log_upper validB (v := (4087/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node125 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (851/500) ≤ (28332761481249155714224086411616729703154441771545293414224280232932378199119684807859178247421938131064810894037943422141942372691443304628674500988620586457339391368864645262259265043/6973231982481223719958267458149282866567960227210687059791478957541341196557365067922254020842465061232958995824365173254359887594597883207448042899920929210143673902012825600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/500))/(9/10) = (683/900) by norm_num,
    show ((477/200 : ℝ)+(851/500))/(9/10) = (4087/900) by norm_num]
  linarith only [left125,right125]

private theorem left126 : conjugate Profile.B validB (203/300) ≤ (1501425066321839137905664595935964897510835185252886803/351059792520988077581473090721571048783872000000000000) := by
  rw [conjugate_tail validB (v := (203/300)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right126 : conjugate Profile.B validB (1387/300) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/28649202027590199135004153281503831319780974017014113778901780450314202913727592830444069606862280080178231192752521237231066955782218493970024418670804937) := by
  apply (conjugate_log_upper validB (v := (1387/300)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node126 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (222/125) ≤ (5641154146138174519430700711690117388238807052600975026999353609039639132110917936390004384285511061268110279533179915721999832105473370252446707718236860882458981111083803313619763/1186905504559141709028740101721969207027151497062511104680317582246102726832317813572875311047663417007873334914145728837129611503812365833349120351050985486517355990220800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(222/125))/(9/10) = (203/300) by norm_num,
    show ((477/200 : ℝ)+(222/125))/(9/10) = (1387/300) by norm_num]
  linarith only [left126,right126]

private theorem left127 : conjugate Profile.B validB (461/900) ≤ (4876521709368934698865295169805564811428993184558660409/797234307153573910172704900604158884184064000000000000) := by
  rw [conjugate_tail validB (v := (461/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right127 : conjugate Profile.B validB (4309/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/294664799921576197066050450637981015955463475851258217242848856472316923621192335823521111369529669103935068916947597268753808102816145151137718089599951191657) := by
  apply (conjugate_log_upper validB (v := (4309/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node127 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/250) ≤ (62810057026251250665503161555860560275285172347097218810476356117040578230348874579919046111089481798253595649023134682062150570554566807556905999285306668198384594561333210097459265043/9240926282257825644858063876414024748416430876950496286306308357697919936126278994388770584274086882765037283039128960843389212338614484826788695489959588318629748391490355200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/250))/(9/10) = (461/900) by norm_num,
    show ((477/200 : ℝ)+(481/250))/(9/10) = (4309/900) by norm_num]
  linarith only [left127,right127]

end SpencerDiscrepancy.WallData.B
