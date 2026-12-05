import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left104 : conjugate Profile.B validB (3731/3600) ≤ (3689985957458042102455084514687991307446438867758660409/1613059219083505563370044459953425594843136000000000000) := by
  rw [conjugate_tail validB (v := (3731/3600)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right104 : conjugate Profile.B validB (15349/3600) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/70174366190586521957426688202630075261055709531589694692093724532168778781855389851367699127481503362275087244793380753240457872205893529587131726241151191657) := by
  apply (conjugate_log_upper validB (v := (15349/3600)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node104 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5809/4000) ≤ (11327164994084319890676776695935087840382208771418061098451819951536714461678530391971839053269523715111742014680851536132984404735526304310685658034372802915458793317387509822659265043/4452768102333625831011269917373839315535037514113675126884216148175521323782158273919812581357243035020629643003288658369095684990722602693502318143073781573240230821350604800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5809/4000))/(9/10) = (3731/3600) by norm_num,
    show ((477/200 : ℝ)+(5809/4000))/(9/10) = (15349/3600) by norm_num]
  linarith only [left104,right104]

private theorem left105 : conjugate Profile.B validB (1847/1800) ≤ (2010423045131703130902465268577610010762029964568847/864679291923615954634170174191061696512000000000000) := by
  rw [conjugate_tail validB (v := (1847/1800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right105 : conjugate Profile.B validB (7693/1800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/72178595860208593473051734269346918410271832588491271180063048049382716484651421997661157352169140749197025313228000832852174711590210605714505968659951191657) := by
  apply (conjugate_log_upper validB (v := (7693/1800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node105 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2923/2000) ≤ (906776501903217819979145923159631088066071522566458152702915280532214603901087509784804300574330761433755494020344405116428236813205070540171688745265027272020778038158947587397267/350724992722380392884033094048819816521961233722515928310288656616171233877989057702355790409378669485409168499284520792970020958111610387453615560635900568187258195148800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2923/2000))/(9/10) = (1847/1800) by norm_num,
    show ((477/200 : ℝ)+(2923/2000))/(9/10) = (7693/1800) by norm_num]
  linarith only [left105,right105]

private theorem left106 : conjugate Profile.B validB (7351/7200) ≤ (3724884067808362472937737769250272881092984582958660409/1589064368732625220628946237619623632764928000000000000) := by
  rw [conjugate_tail validB (v := (7351/7200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right106 : conjugate Profile.B validB (30809/7200) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/73202072247368990202503126028034929659448834154426634973030352574611192632410034677178838364229133790805442679087218980290963343495773866054385589869351191657) := by
  apply (conjugate_log_upper validB (v := (30809/7200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node106 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11729/8000) ≤ (11926993935177737853932527705466935672061440327521675939486619300470881342828685966298028063722052891451116249233557600925869662804004905830786535553865077782614638888579295124859265043/4575790503444478024153841954167682843761104593266479886786773877716451158040104152725565612899344498325067677978937803200959525880693373158435870589448207011175327916942950400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11729/8000))/(9/10) = (7351/7200) by norm_num,
    show ((477/200 : ℝ)+(11729/8000))/(9/10) = (30809/7200) by norm_num]
  linarith only [left106,right106]

private theorem left107 : conjugate Profile.B validB (1219/1200) ≤ (1245505590419489754366207395812566690769499940452886803/527022028427443924349526721169452104024064000000000000) := by
  rw [conjugate_tail validB (v := (1219/1200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right107 : conjugate Profile.B validB (5141/1200) ≤ (342902039790796181474205094469596872704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/191626568688664920840982409990841064235812277131929069201023570382905220408206054987382510462312411559732030930612857817379668116199440193378776647713) := by
  apply (conjugate_log_upper validB (v := (5141/1200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node107 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5883/4000) ≤ (31319161797791816809501077885075427420809718631538715240853088382633987938347357119919706951774177655495512158701600656396361328301238701328093315748944379500938121433806142587/11918099681303744101966737721475679187232893342025738563325521268984512971323844434532190749310035988822650972214991481470678687108583006639218106334158202226697830400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5883/4000))/(9/10) = (1219/1200) by norm_num,
    show ((477/200 : ℝ)+(5883/4000))/(9/10) = (5141/1200) by norm_num]
  linarith only [left107,right107]

private theorem left108 : conjugate Profile.B validB (14591/14400) ≤ (3742333122983522658179064396531413667916257440558660409/1577066943557185049258397126452722651725824000000000000) := by
  rw [conjugate_tail validB (v := (14591/14400)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right108 : conjugate Profile.B validB (61729/14400) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/74764557775765950593511323866273476704033910440160449724058441533978546556089859755043509589534839235463874940816611152629731936996765518784445646683451191657) := by
  apply (conjugate_log_upper validB (v := (61729/14400)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node108 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (23569/16000) ≤ (12238326841933666537478300829209631594053511883716557380878289213624200297132731608147497191856564602332843028984743095202304101716076587291573833059472877323266187293709562775959265043/4638175366750809114564113213413522089308051595333696815059240011823058006160654717502281223379447966428359790374152263050154311041380028614249757107035970339618542384739123200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23569/16000))/(9/10) = (14591/14400) by norm_num,
    show ((477/200 : ℝ)+(23569/16000))/(9/10) = (61729/14400) by norm_num]
  linarith only [left108,right108]

private theorem left109 : conjugate Profile.B validB (7277/7200) ≤ (3748149474708576053259506605625127263524015059758660409/1573067801832038325468214089397088991379456000000000000) := by
  rw [conjugate_tail validB (v := (7277/7200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right109 : conjugate Profile.B validB (30883/7200) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/75292761478108755292593245116734817828864273099048432759130562316319455576337375980469380975688540345588497225392223420294369427141543581286529832288151191657) := by
  apply (conjugate_log_upper validB (v := (30883/7200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node109 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11803/8000) ≤ (12343842325661542196902620468069509306954495447497672121922039517764169832043245765628633184673546511417283418108899838143904826211588747635337256385525963070660041483498818659659265043/4659098961460255783275279082751552014973399820399200620175036455501348130864816953698608535294546208763302279567811363421673586159184243884474061740770296078651564380671180800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11803/8000))/(9/10) = (7277/7200) by norm_num,
    show ((477/200 : ℝ)+(11803/8000))/(9/10) = (30883/7200) by norm_num]
  linarith only [left109,right109]

private theorem left110 : conjugate Profile.B validB (1613/1600) ≤ (1251321942144543149446649604906280286377257559652886803/523022886702297200559343684113818443677696000000000000) := by
  rw [conjugate_tail validB (v := (1613/1600)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right110 : conjugate Profile.B validB (6867/1600) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/11556880993243068158554868017284967074485946060687976263443380678018479034817257934305076861257061772567780848067895347327523729109592817025043860370804937) := by
  apply (conjugate_log_upper validB (v := (6867/1600)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node110 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (23643/16000) ≤ (38726794835812772489789273736030303633985706194596893762440245630216339369068210190551540051496489244647104103746403818192804613120817610053290110919872537005066633023196204359587/14557532779425705940777759550501582853501345283188797166572910874836171327956293243533403704589244960709205825491331968880176537570828105552953153555582390436771486105600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23643/16000))/(9/10) = (1613/1600) by norm_num,
    show ((477/200 : ℝ)+(23643/16000))/(9/10) = (6867/1600) by norm_num]
  linarith only [left110,right110]

private theorem left111 : conjugate Profile.B validB (181/180) ≤ (3759782178158682843420391023812554454739530298158660409/1565069518381744877887848015285821670686720000000000000) := by
  rw [conjugate_tail validB (v := (181/180)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right111 : conjugate Profile.B validB (773/180) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/76360388257867357281725036278477535954516322441107184317304823405756425547418687630083279990272330406711904543129454705411913955794883536178794453497551191657) := by
  apply (conjugate_log_upper validB (v := (773/180)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node111 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/25) ≤ (256275972890260959809083392372239178532470574138640326792808044140439550177920328643586087768527071055686160742541773123868128261445680853517360666325271390261468253983593478103250307/95941598153234215059763383889533048946267937007771824063229049520892316036329210408815854581827440963367846774849719969312155095328443360648865509118592760266235390459904000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/25))/(9/10) = (181/180) by norm_num,
    show ((477/200 : ℝ)+(37/25))/(9/10) = (773/180) by norm_num]
  linarith only [left111,right111]

end SpencerDiscrepancy.WallData.B
