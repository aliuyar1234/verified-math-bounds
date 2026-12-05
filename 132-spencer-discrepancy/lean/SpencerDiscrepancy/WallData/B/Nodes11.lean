import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left88 : conjugate Profile.B validB (3179/1800) ≤ (8396620659298517166047188092730799753919899686998587/11324369478306058906264418136644108523388659375000000) := by
  let k : Knot := ⟨937982290194381787183624948118104958097560129796833280000000000000000, 2216503305616117068547256581551090352581923311765143648141836288000000, 1334102835293836638543559895938539623933190369930663742201599899992064⟩
  let c : Step := ⟨519516298467111529236350347204094012688484961344740936982561105399680, ⟨938758765600171838331955763472507362864197182884413440000000000000000, 2217874795537865849549197468521490155878092486340761180830695424000000, 1333568653052399121144315997438384703439619676724478344413255579992064⟩⟩
  have hm : InCell k c Cells.B.Block048.start Cells.B.Block048.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift48 hm) (v := (3179/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right88 : conjugate Profile.B validB (6361/1800) ≤ (33338651281038032545024952275037084477897002882589593/2399372042669510580386707888968587006206595894384765625) := by
  let k : Knot := ⟨28171498316320293225377394576912247939550582333767680000000000000000, 110047659152128987745339610063795667904727036971047392827670528000000, 2668731206170867477301179566997565110505076221477021219662796699992064⟩
  let c : Step := ⟨7862392216822215316641073527510896401648635898065731167268509058204535, ⟨28195763172751232323762732556737323088507990242754560000000000000000, 110133407264418595068024066729818364973402923786766173524197376000000, 2668478570310967882634160880786961570737073458020030342217799579992064⟩⟩
  have hm : InCell k c Cells.B.Block009.start Cells.B.Block009.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift9 hm) (v := (6361/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node88 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1591/2000) ≤ (1223631465073800104509379223369513004012315624093191878236085741/1457939363790268712810951281746062108074716161772295679062500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1591/2000))/(9/10) = (3179/1800) by norm_num,
    show ((477/200 : ℝ)+(1591/2000))/(9/10) = (6361/1800) by norm_num]
  linarith only [left88,right88]

private theorem left89 : conjugate Profile.B validB (1571/900) ≤ (2084672881343305060253034804823038919705335968558660409/2716822335224001329460562687308315850440704000000000000) := by
  rw [conjugate_tail validB (v := (1571/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right89 : conjugate Profile.B validB (3199/900) ≤ (33121799865966662082109891454409271298945989035089593/2519220847705569517811205857145411669312738081884765625) := by
  let k : Knot := ⟨26715606930463947322257115787407739002106107794554880000000000000000, 104887673875289268544914252898020419234395711859032722556059648000000, 2684267745431351854015432842225740263241647370527015762724853659992064⟩
  let c : Step := ⟨8255119270048426908368180496888895419722089923030964805481421618364535, ⟨26739871786894886420642453767232814151063515703541760000000000000000, 104973921007828583055988468171626154920674618144470317972586496000000, 2684002490392192115686433700428723629340675923457018165402736539992064⟩⟩
  have hm : InCell k c Cells.B.Block008.start Cells.B.Block008.steps := mem_of_lookup (i := 77) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift8 hm) (v := (3199/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node89 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/500) ≤ (33166325040395920815618847132493638920847479043083843999306053368481/38245893030581176421820528554063189515048804448493266534400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/500))/(9/10) = (1571/900) by norm_num,
    show ((477/200 : ℝ)+(407/500))/(9/10) = (3199/900) by norm_num]
  linarith only [left89,right89]

private theorem left90 : conjugate Profile.B validB (767/450) ≤ (2177734508944159381540110150322456449429457875758660409/2652836067621653748817634094418177284898816000000000000) := by
  rw [conjugate_tail validB (v := (767/450)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right90 : conjugate Profile.B validB (809/225) ≤ (32705775704207985213901853360945057612430718066261468/2779319761703953634703431083711964658413437267822265625) := by
  let k : Knot := ⟨24010075438414237852291931036911859893355125942517760000000000000000, 95215908503196747472667639265402852225490338768640952653316096000000, 2715330710049057574141106666534315628415968444076939944294553499992064⟩
  let c : Step := ⟨9107425473778952000081252533291946939961824726608654216220796571101975, ⟨24022207866629707401484600026824397467833829897011200000000000000000, 95259532085370819627319002649160772981207423493361311961579520000000, 2715184389298159600586229478874188670347264769592973183213311899992064⟩⟩
  have hm : InCell k c Cells.B.Block007.start Cells.B.Block007.steps := mem_of_lookup (i := 83) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift7 hm) (v := (809/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node90 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (851/1000) ≤ (7623766436469644017622290543269641606968860970324286052241492550093/8240171488579539423745066812986641097285069832742187827200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/1000))/(9/10) = (767/450) by norm_num,
    show ((477/200 : ℝ)+(851/1000))/(9/10) = (809/225) by norm_num]
  linarith only [left90,right90]

private theorem left91 : conjugate Profile.B validB (499/300) ≤ (756932045515004567609061831940624659717859927652886803/862949933339768722724901833842679573118976000000000000) := by
  rw [conjugate_tail validB (v := (499/300)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right91 : conjugate Profile.B validB (1091/300) ≤ (398948032421047648350737365932417973469900166081353/37895058996874004937158152925852991624274606884765625) := by
  let k : Knot := ⟨21559324938889388915372795074579269848656927134842880000000000000000, 86354151610709317197619922003052368783952411897997046944104448000000, 2746384318223619843420583318502073336582912059076035031350056859992064⟩
  let c : Step := ⟨10058303064624176334723395954487110916142589872840340735050725786051495, ⟨21571457367104858464565464064491807423135631089336320000000000000000, 86398273980341642712109071040347219327162085332667665452367872000000, 2746222720584263643628816245075420544129333974000003535438550939992064⟩⟩
  have hm : InCell k c Cells.B.Block006.start Cells.B.Block006.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift6 hm) (v := (1091/300)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node91 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/125) ≤ (180233605610082760563195616976412444515763351732123897288892750219/182736588367598949678106719441351788969431477778330419200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/125))/(9/10) = (499/300) by norm_num,
    show ((477/200 : ℝ)+(111/125))/(9/10) = (1091/300) by norm_num]
  linarith only [left91,right91]

private theorem left92 : conjugate Profile.B validB (1423/900) ≤ (2456919391746722345401336186820709038601823597358660409/2460877264814611006888848315747761588273152000000000000) := by
  rw [conjugate_tail validB (v := (1423/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right92 : conjugate Profile.B validB (3347/900) ≤ (31609571169773410942874700465388781192539577008214593/3755482270251741786637302217076610666286805297900390625) := by
  let k : Knot := ⟨17337239919905985796323986585016193930067950971125760000000000000000, 70831362361184427020405648746959126206701414500454576628432896000000, 2808478891379590572350613754603045897879593747796604526520637339992064⟩
  let c : Step := ⟨12306167633423649183741070051357284103304651028348501551206962605979855, ⟨17349372348121455345516655574928731504546654925619200000000000000000, 70876482057937765719051884135563142841857569174687844736696320000000, 2808281179337479099304870059582839469459954571770011204257781659992064⟩⟩
  have hm : InCell k c Cells.B.Block003.start Cells.B.Block003.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift3 hm) (v := (3347/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node92 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/500) ≤ (8253142824488082069400894822447919591414142806180072094520618809199/7377597461326432182459479966457499329931001683137055948800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/500))/(9/10) = (1423/900) by norm_num,
    show ((477/200 : ℝ)+(481/500))/(9/10) = (3347/900) by norm_num]
  linarith only [left92,right92]

private theorem left93 : conjugate Profile.B validB (1349/900) ≤ (2643042646948430987975486877819544098050067411758660409/2332904729609915845602991129967484457189376000000000000) := by
  rw [conjugate_tail validB (v := (1349/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right93 : conjugate Profile.B validB (3421/900) ≤ (31017860112948112020572349098513170849621053209855218/4614163347048206742220159711288179030074608958642578125) := by
  let k : Knot := ⟨13891630306712633825605993449855522778116027894988800000000000000000, 57880034787528066562812346047711140459174635056161362521620480000000, 2870609999899751781535423569977568124580407131516545194046986139992064⟩
  let c : Step := ⟨15119940276796474839514284305381120383167064245584095104358273942938915, ⟨13903762734928103374798662439768060352594731849482240000000000000000, 57926152325347085571711663882007801256150448980168075749883904000000, 2870367081522741401517556710434499472893226991210701415151769499992064⟩⟩
  have hm : InCell k c Cells.B.Block001.start Cells.B.Block001.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift1 hm) (v := (3421/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node93 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/250) ≤ (76169521558434335898116726387430611364087063899455558787920692824789/60151615265679419879635065841452346363226449220662355558400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/250))/(9/10) = (1349/900) by norm_num,
    show ((477/200 : ℝ)+(259/250))/(9/10) = (3421/900) by norm_num]
  linarith only [left93,right93]

private theorem left94 : conjugate Profile.B validB (17/12) ≤ (943055300716713210183212522939459719166103742052886803/734977398135073561439044648062402442035200000000000000) := by
  rw [conjugate_tail validB (v := (17/12)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right94 : conjugate Profile.B validB (233/60) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/3773043503005046188341880664650117712595794001955614152097334756309393399850423877007924481045774541391455003836541973956208949714863903872858521070804937) := by
  apply (conjugate_log_upper validB (v := (233/60)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node94 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/100) ≤ (468512950259531054337283886135090909478323059176639369755538660456724942167990663340326410430537975874322015005854543140808285977752735814293468293217005937075833994271473713619763/327256528235403748110046914217554919488009565638162606142715752863292159146477182038816224226852098371445787557775090240605879565982877675188864171037627766578543329280000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/100))/(9/10) = (17/12) by norm_num,
    show ((477/200 : ℝ)+(111/100))/(9/10) = (233/60) by norm_num]
  linarith only [left94,right94]

private theorem left95 : conjugate Profile.B validB (1201/900) ≤ (3015289157351848273123788259817214216946555040558660409/2076959659200525523031276758406930195021824000000000000) := by
  rw [conjugate_tail validB (v := (1201/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right95 : conjugate Profile.B validB (3569/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/31010128911226843303847107760071831211558142959725906723096244042002954609464198295329119634241784871406109559712022817071409010528561162276578696095951191657) := by
  apply (conjugate_log_upper validB (v := (3569/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node95 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (148/125) ≤ (4098934227183715681207598729932919149247400961731327497330943796375198279463291797270287401225193712201350459396721661578986529603034102439785538739307302425545191631771327313459265043/2533569956281986119427660303822428320388282972880777309785234037378837338671056559206498379529048152814805953939507178768916711062325949755581846430519593821295912893231923200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(148/125))/(9/10) = (1201/900) by norm_num,
    show ((477/200 : ℝ)+(148/125))/(9/10) = (3569/900) by norm_num]
  linarith only [left95,right95]

end SpencerDiscrepancy.WallData.B
