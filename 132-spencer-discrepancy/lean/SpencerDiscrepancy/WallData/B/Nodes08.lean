import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left64 : conjugate Profile.B validB (6839/3600) ≤ (13752988694829734976435398809841706011626560180012799/23377944739257701646062062029276389240579121826171875) := by
  let k : Knot := ⟨793557864717432273594093292199257671503068255506923520000000000000000, 1951790279747280831790728583040368276006333678114167618894036992000000, 1434661574275695773555468549957149984247807263579329780341217179992064⟩
  let c : Step := ⟨536242805393019170249591714147472925965902826223902158914122245641275, ⟨794334340123222324742424107553660076269705308594503680000000000000000, 1953265158338691977735670340239321926590408123866919886942896128000000, 1434110193338110579585766562728467818992148403904367648030791579992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (6839/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right64 : conjugate Profile.B validB (12241/3600) ≤ (17458901729532329264171315418000502587254895433286984/880218692420285547919015226242085810081690267431640625) := by
  let k : Knot := ⟨39527451125999791269715569135047417651617483739627520000000000000000, 149382653805277798155649629104059012391013135608575897362235392000000, 2567923435732503489720232722529641488469309274136459518006466459992064⟩
  let c : Step := ⟨5768696536687893023453963879652329706696527790919782275027225224508670, ⟨39551715982430730368100907114872492800574891648614400000000000000000, 149465163824245975613855619416389274149918471455397961258762240000000, 2567738074894496988393484407768039279601320377943785955052165019992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 93) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (12241/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node64 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2701/4000) ≤ (4476364822703309702048856196387350562723970616163336542143587958/6624849281185069863171955066001226637664368876593374670263671875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2701/4000))/(9/10) = (6839/3600) by norm_num,
    show ((477/200 : ℝ)+(2701/4000))/(9/10) = (12241/3600) by norm_num]
  linarith only [left64,right64]

private theorem left65 : conjugate Profile.B validB (4547/2400) ≤ (10773228546377717181685537071147549980421202268950927/18145651753178761719383434281528426411324806396484375) := by
  let k : Knot := ⟨798993192557962631632408999680074504869527627119984640000000000000000, 1962102531619447178751881716497130137851195964623907566276050944000000, 1430805313689771696406996658055941892532226675210031303758387099992064⟩
  let c : Step := ⟨535145887001189749801357568184830622702396845413662834143520307581825, ⟨799769667963752682780739815034476909636164680207564800000000000000000, 1963573445667914192678601529880562890425958469724546242004910080000000, 1430255060636580024638176393655140041397333717959630691190118299992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (4547/2400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right65 : conjugate Profile.B validB (8173/2400) ≤ (215040950206246344467631742659618305557611826673489/10989807480932550970334408131862460690321463476562500) := by
  let k : Knot := ⟨39042153997381009302008809538545914672469325559889920000000000000000, 147731197850199181740790997174633634675740346106417873191698432000000, 2571652582564648514254394772724081069619522062205869787714099099992064⟩
  let c : Step := ⟨5833943378961991633515177881304002443986547077919099859419735565913720, ⟨39066418853811948400394147518370989821426733468876800000000000000000, 147813827661129158562904607404387293233910379883071483968225280000000, 2571465125202880659232644679338775261517252021016411089104476059992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 73) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (8173/2400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node65 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5439/8000) ≤ (84370540243232713075526381703693806149808908645046072883648187/123816200340288714654621720663588662289116088993123172558593750) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5439/8000))/(9/10) = (4547/2400) by norm_num,
    show ((477/200 : ℝ)+(5439/8000))/(9/10) = (8173/2400) by norm_num]
  linarith only [left65,right65]

private theorem left66 : conjugate Profile.B validB (5449/2880) ≤ (97320416223213591871723554934552562746371216862120843/163170943737940211399332895965074370297099283935546875) := by
  let k : Knot := ⟨801322618775332785077401445743281719169438786382725120000000000000000, 1966513576810359123688584839129422104985568757577101827062628352000000, 1429155027563858931169972282434241364278281908243850731207464859992064⟩
  let c : Step := ⟨534687382882632526361837773584697980708377381343689749462601820203925, ⟨802099094181122836225732261097684123936075839470305280000000000000000, 1967982794227508000470147920783408677722261902651749908231487488000000, 1428605245958355198947146176240442443211972308294003466766325659992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (5449/2880)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right66 : conjugate Profile.B validB (1963/576) ≤ (34817702402820648566281936868268965335969742396808343/1791505862487304386101188124013478526323818058154296875) := by
  let k : Knot := ⟨38775240576640679219770091760470088033937838561034240000000000000000, 146821871519119582424341131420448708156724782511781247769903104000000, 2573721647870136125454307845291451589576490410878424010461747099992064⟩
  let c : Step := ⟨5870503406358015661724993070681360602873941013440498805408744460412005, ⟨38799505433071618318155429740295163182895246470021120000000000000000, 146904567794769936951831308016521897698145211544056408626429952000000, 2573533015754717672169300346220691153321777166804991406080726939992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 62) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (1963/576)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node66 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2183/3200) ≤ (2509084029486110734547246210578320015898154155001411064791058532/3666660298307815013154124933554095247396353817635516779833984375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2183/3200))/(9/10) = (5449/2880) by norm_num,
    show ((477/200 : ℝ)+(2183/3200))/(9/10) = (1963/576) by norm_num]
  linarith only [left66,right66]

private theorem left67 : conjugate Profile.B validB (3401/1800) ≤ (48828279291855379359439375511396370284043595413208859/81493834892707445683521087932088980606061474316406250) := by
  let k : Knot := ⟨804428520398492989670724707160891338235986998733045760000000000000000, 1972387055784580665913436567882188350453617287312054609978064896000000, 1426956831366392390444448126303252661721925564323035992602122139992064⟩
  let c : Step := ⟨534086820872133265157438224724690034795271525990461616624617033781740, ⟨805204995804283040819055522515293743002624051820625920000000000000000, 1973854013267936628800377668800939464023719453290257763146924032000000, 1426407667276762245441447585209699939524863959155753990786324379992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 20) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (3401/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right67 : conjugate Profile.B validB (6139/1800) ≤ (34780276196376910682476253791326182108101251022120843/1801778562352747763089360655452172225744853659326171875) := by
  let k : Knot := ⟨38532592012331288235916711962219336544363759471165440000000000000000, 145994574731555647013239931009575551447385719662292640804634624000000, 2575613907179486159906674232610387650215186573901717523099228059992064⟩
  let c : Step := ⟨5904165545464192455087475267021075381742066775387114766982632470750765, ⟨38556856868762227334302049942044411693321167380152320000000000000000, 146077331792258985116975190108890517946369960809006355261161472000000, 2575424193425906619567630323110913011361974010067327636455495579992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 52) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (6139/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node67 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1369/2000) ≤ (2320344026376454483117727211662037796964034718860889368510844661/3376581388108152843073270055082468004981435865492257531259765625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1369/2000))/(9/10) = (3401/1800) by norm_num,
    show ((477/200 : ℝ)+(1369/2000))/(9/10) = (6139/1800) by norm_num]
  linarith only [left67,right67]

private theorem left68 : conjugate Profile.B validB (3019/1600) ≤ (5445682050668079009920942364109400077799102245452026/9047370697473128735816387343966900646678757958984375) := by
  let k : Knot := ⟨806757946615863143115717153224098552535898157995786240000000000000000, 1976786234625044664406250033310261848145431350426832507244642304000000, 1425309795526499766592325686207590356678802535281049895021516699992064⟩
  let c : Step := ⟨533644454636870892378203919185272669592925923528787195069868994181570, ⟨807534422021653194264047968578500957302535211083366400000000000000000, 1978251498810593126848951576205207984490733263036332274813501440000000, 1424761086291101887201101853746713680658467867778457279318661019992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 23) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (3019/1600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right68 : conjugate Profile.B validB (5461/1600) ≤ (3860454997006167270909923170192214483628264562075927/201353042899754749440652595839617494904942559130859375) := by
  let k : Knot := ⟨38289943448021897252063332163968585054789680381296640000000000000000, 145166668173736522589309632676545878584785679763761089839366144000000, 2577517055706828812952943149662984791840118110880328627964549019992064⟩
  let c : Step := ⟨5938240974127678501580537242316436552902744786514849016107932502695145, ⟨38314208304452836350448670143793660203747088290283520000000000000000, 145249486369173881060550276186930760057986549051149712455892992000000, 2577326247035190691391525621555660264007350399147103217552660379992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 42) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (5461/1600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node68 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (10989/16000) ≤ (520366534714904594528371648823464408306953483765030141615313994/754056936134082521750575482905756508949777726794584652802734375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(10989/16000))/(9/10) = (3019/1600) by norm_num,
    show ((477/200 : ℝ)+(10989/16000))/(9/10) = (5461/1600) by norm_num]
  linarith only [left68,right68]

private theorem left69 : conjugate Profile.B validB (13567/7200) ≤ (7025967195705730776208633361565705941239839629654837/11619710151404701524127736895526223418033335449218750) := by
  let k : Knot := ⟨809863848239023347709040414641708171602446370346106880000000000000000, 1982643907249009079643461497345437354306910429279618342320078848000000, 1423115855711160466565297318800447360236377598574088764086753179992064⟩
  let c : Step := ⟨533065334779369269567870245177749291307129505421857232173997625348700, ⟨810640323644813398857371229996110576369083423433687040000000000000000, 1984106915865969473023715179726348744877587332884494155968937984000000, 1422567741944171285763908422052580649239215316142387613437204379992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (13567/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right69 : conjugate Profile.B validB (24593/7200) ≤ (4338646459340690643879829294811758452730412213946746/227838087569238317793082574088095932546742102197265625) := by
  let k : Knot := ⟨38047294883712506268209952365717833565215601291427840000000000000000, 144338148325229430017727013021981487295297412977134695994097664000000, 2579431227616671544979594948924955035531352254910862487017953179992064⟩
  let c : Step := ⟨5972737448109971139711106893248363075969247109865183677270516084046520, ⟨38071559740143445366595290345542908714173009200414720000000000000000, 144421028009388840915576951714194885525683204653178299730624512000000, 2579239310497867766385886267900831195017535525510313024887920539992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 32) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (24593/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node69 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5513/8000) ≤ (885985594402599097733721139670146996054583827316106316060412719/1278474199460701236411563569330826411216473340971541831689453125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5513/8000))/(9/10) = (13567/7200) by norm_num,
    show ((477/200 : ℝ)+(5513/8000))/(9/10) = (24593/7200) by norm_num]
  linarith only [left69,right69]

private theorem left70 : conjugate Profile.B validB (27097/14400) ≤ (49366836102053546994927902711443122796028833220786984/81272917981069198182706941389221603364637831884765625) := by
  let k : Knot := ⟨812193274456393501154032860704915385902357529608847360000000000000000, 1987031242716074573398425804875663007808282157990548457186656256000000, 1421471954348987567007792968228014146237200220146744322681149339992064⟩
  let c : Step := ⟨532638995878143199192733386583479577544053622057662828167795870533870, ⟨812969749862183552302363676059317790668994582696427520000000000000000, 1988492561249718974258035047890610716425229994395277961715515392000000, 1420924278956445041546656207197691010592241451863566887015618459992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 30) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (27097/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right70 : conjugate Profile.B validB (49223/14400) ≤ (34675519631164914129481556829395389062490037325558343/1833362932563165428365902238254620834029743498193359375) := by
  let k : Knot := ⟨37804646319403115284356572567467082075641522201559040000000000000000, 143509011622087337059909800993115186859994934407716642628829184000000, 2581356559600202716688991565522202069514381103582194996540282779992064⟩
  let c : Step := ⟨6007662919818580593515294248644568603757111491213462348141510407635265, ⟨37828911175834054382741910547292157224598930110545920000000000000000, 143591953153344913979145165306470614330720353528306028125356032000000, 2581163520249597957079586639503011038793937227716844234687846299992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 22) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (49223/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node70 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11063/16000) ≤ (14307381439050738726439688658253938495754880211112922493232090382/20558745073988747961206902573617642129349978170771483029326171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11063/16000))/(9/10) = (27097/14400) by norm_num,
    show ((477/200 : ℝ)+(11063/16000))/(9/10) = (49223/14400) by norm_num]
  linarith only [left70,right70]

private theorem left71 : conjugate Profile.B validB (451/240) ≤ (611605692933535162409816691283436658478147421985989/1002318554148736275746569335118363911226647265625000) := by
  let k : Knot := ⟨815299176079553705747356122122525004968905741959168000000000000000000, 1992873139071143511042100428655444264433167942717880488742092800000000, 1419282117027520248234856048464582463531084844870324097399592859992064⟩
  let c : Step := ⟨532081176374764271015531428226067289200367669538722664223713345181360, ⟨816075651485343756895686937476927409735542795046748160000000000000000, 1994332206243247126519736919189221905734846800615473624630951936000000, 1418735015201723389334163853573856673968228090975381819882936219992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 34) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (451/240)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right71 : conjugate Profile.B validB (821/240) ≤ (1924619587210937040189184601386594163265877234592651/102453031709195956999611169417426036434411365185546875) := by
  let k : Knot := ⟨37561997755093724300503192769216330586067443111690240000000000000000, 142679254456026815558355827073436746507318644390316918863560704000000, 2583293190939508471787781534436657226670004371882905780884019099992064⟩
  let c : Step := ⟨6043025544163661225888282328632629063364295793532920321713467902214010, ⟨37586262611524663398888530749041405735024851020677120000000000000000, 142762258197229900302740643218631599976931289208984205160087552000000, 2583099015310432306101082375253870534811146585244522829509498779992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 12) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (821/240)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node71 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/160) ≤ (401032613842033797179280812437189064368858479899452393975326319/573836157105899808292960873930606940006362733239836730429687500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/160))/(9/10) = (451/240) by norm_num,
    show ((477/200 : ℝ)+(111/160))/(9/10) = (821/240) by norm_num]
  linarith only [left71,right71]

end SpencerDiscrepancy.WallData.B
