import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left56 : conjugate Profile.A validA (1183/600) ≤ (623989228966092886016908939067662744407467478082166189/1202662185864230628758352633790518482019711547851562500) := by
  let k : Knot := ⟨229248053928476520761537917649157790225038202221101056000000000000000, 575490011466866795853189087722917207225952763545500292873443082240000, 469341988695534268049332399749898378108447206964987969068281215582208⟩
  let c : Step := ⟨172375564257178931402027365737833194646490525186568994090173301811875, ⟨229411919585323180175949310013453113877808065124761600000000000000000, 575813103782568345382572648885618710597225494474100368383934464000000, 469223311347834241716713053133536022138854294542007983804460415582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 79) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift65 hm) (v := (1183/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right56 : conjugate Profile.A validA (1997/600) ≤ (247087452074084073825234695350417077320412259865759939/10799093151546467390557188350343719591257498168945312500) := by
  let k : Knot := ⟨14645493080670185163018192558894551466306497014661120000000000000000, 54190851670796906740267642565188232018935533249959059086167244800000, 792198469479367722444849023158622868397358550016530193557958015582208⟩
  let c : Step := ⟨1547816001320428171155296829871970915243593932056189893737948527484375, ⟨14655734684223101376418904581663009194604613446139904000000000000000, 54224938600947903176239583663699525871306025133999956829572956160000, 792131866833802807819032436231561089124343221676756552362438015582208⟩⟩
  have hm : InCell k c Cells.A.Block034.start Cells.A.Block034.steps := mem_of_lookup (i := 78) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift34 hm) (v := (1997/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node56 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1221/2000) ≤ (6264181623179274945312796247898327911851621575352524126893235338/10407146831782902458056058752774355196550317175288920135498046875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1221/2000))/(9/10) = (1183/600) by norm_num,
    show ((477/200 : ℝ)+(1221/2000))/(9/10) = (1997/600) by norm_num]
  linarith only [left56,right56]

private theorem left57 : conjugate Profile.A validA (7061/3600) ≤ (875418100871578913811339685954830406492881766487055829/1655429397152778907136772520103272371177659179687500000) := by
  let k : Knot := ⟨232689232722256368464177157299359586933205323197972480000000000000000, 582257824882859020400037723108085109370041020107080787777762099200000, 466856809312722634687591862901870078387688895139199590574534015582208⟩
  let c : Step := ⟨171361618374156534519270755502436943972186623969193065096775732142500, ⟨232853098379103027878588549663654910585975186101633024000000000000000, 582579206439406991655096266526525659057184959015392588856253480960000, 466738830047773646820294961977659218507611797885839464599596415582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 100) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift65 hm) (v := (7061/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right57 : conjugate Profile.A validA (12019/3600) ≤ (130209758682272101180858519867203867935727417041201953/5850576081915303041230201816619834181876248657226562500) := by
  let k : Knot := ⟨14276795352765201480592559739230073247574305481424896000000000000000, 52961798614367345477952996999519159423572830116016730467561635840000, 794624686995331718503927904284002260665591117898932255120633215582208⟩
  let c : Step := ⟨1583934024630812799076486182582397558135121985950013050647065325436875, ⟨14287036956318117693993271761998530975872421912903680000000000000000, 52995989911413057066624508837684446082919807942142916146967347200000, 794556530188352918304311139751699387853378400480458785034284415582208⟩⟩
  have hm : InCell k c Cells.A.Block034.start Cells.A.Block034.steps := mem_of_lookup (i := 42) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift34 hm) (v := (12019/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node57 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2479/4000) ≤ (351999682819858923135896643242223566496681692529934672078285853/574878761882831463295160577588943870790394531805816699218750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2479/4000))/(9/10) = (7061/3600) by norm_num,
    show ((477/200 : ℝ)+(2479/4000))/(9/10) = (12019/3600) by norm_num]
  linarith only [left57,right57]

private theorem left58 : conjugate Profile.A validA (439/225) ≤ (11533223314041006857641728846426197118121921546214538277/21399852536237351733798727765941438714467238281250000000) := by
  let k : Knot := ⟨236130411516036216166816396949561383641372444174843904000000000000000, 588989811570476677927386190470863867118553235672475711354081116160000, 464385925763792646278043654211216125897642253756144249134329215582208⟩
  let c : Step := ⟨170400286377247993512132044096600960012173023773778320011127106590000, ⟨236294277172882875581227789313856707294142307078504448000000000000000, 589309492197815301611158419166124760102768048260389635184572497920000, 464268608357919473004459912762003353520433959166561975930924415582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 121) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift65 hm) (v := (439/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right58 : conjugate Profile.A validA (1507/450) ≤ (4409282240724028182213819750044774896630148653577819527/203687841504618318002939576288483058888505773925781250000) := by
  let k : Knot := ⟨13908097624860217798166926919565595028842113948188672000000000000000, 51728943053844924971449561891841513314700625754327417912956026880000, 797108308983674586523111387018938118966702469205713584368070015582208⟩
  let c : Step := ⟨1621902135315045889394038909155204356982469175706728717174502131218750, ⟨13918339228413134011567638942334052757140230379667456000000000000000, 51763241186191561417887945629050336995701781021945055496361738240000, 797038518405875149925088714170696078603633997442054518450630015582208⟩⟩
  have hm : InCell k c Cells.A.Block034.start Cells.A.Block034.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift34 hm) (v := (1507/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node58 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (629/1000) ≤ (40288685313604133667447686896079244252888216923389011068348098793/64681914404350458335166215377923731115752758929552744140625000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/1000))/(9/10) = (439/225) by norm_num,
    show ((477/200 : ℝ)+(629/1000))/(9/10) = (1507/450) by norm_num]
  linarith only [left58,right58]

private theorem left59 : conjugate Profile.A validA (2329/1200) ≤ (324809823261438061975304683708817608288705154888153407/591412845025005564404831421561456639844247497558593750) := by
  let k : Knot := ⟨239407724652969404455044244235467856696769702248054784000000000000000, 595368103404727762938288159032364853644433474166383655611908751360000, 462045306533002330287980560500721175080363747593964565486841215582208⟩
  let c : Step := ⟨169532432412633463550586847631861318181268038704967449160450707710625, ⟨239571590309816063869455636599763180349539565151715328000000000000000, 595686172765245861062425123582241362697024508668243052466400133120000, 461928586628330416261334715566475417601834944439740850271890815582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (2329/1200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right59 : conjugate Profile.A validA (4031/1200) ≤ (487903606629610899723304748757607383757320139370191753/23173781031035374387899757007895469828880827148437500000) := by
  let k : Knot := ⟨13549641500508150329142006122669574538408038846431232000000000000000, 50526601349292281363270859468839437080215395134839692253756129280000, 799580806841315466207327060000666044510996998644263071125548415582208⟩
  let c : Step := ⟨1660729682926933256001733633138179010786293292578482882804307523822500, ⟨13559883104061066542542718145438032266706155277910016000000000000000, 50561005837471952920326788263314710831614060593763573933161840640000, 799509345511056083935546289980868293934194323365550991006969215582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift33 hm) (v := (4031/1200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node59 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2553/4000) ≤ (27834401553635341053894027263635280243318552047945863452242963169/43928703082061812862453739107964119527927814778509096777343750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2553/4000))/(9/10) = (2329/1200) by norm_num,
    show ((477/200 : ℝ)+(2553/4000))/(9/10) = (4031/1200) by norm_num]
  linarith only [left59,right59]

private theorem left60 : conjugate Profile.A validA (139/72) ≤ (11854375175509304294795319525314263190865298413284069527/21182566432149114431607314689484232331599449707031250000) := by
  let k : Knot := ⟨242848903446749252157683483885669653404936823224926208000000000000000, 602030712828874587432648831409745812146551726643230378740227768320000, 459600185069575529191157666715445303630209108212093739733036415582208⟩
  let c : Step := ⟨168670105559425301441888635758401707918021947829340616323896644048750, ⟨243012769103595911572094876249964977057706686128586752000000000000000, 602347098973432189473246040279682264708343147182265325546719150080000, 459484058860792184199437078120114396476000257072160731592338815582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 34) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (139/72)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right60 : conjugate Profile.A validA (1213/360) ≤ (4369520575586792227550575274615616518274597514685632027/213395778072881656534372121893966292978724786621093750000) := by
  let k : Knot := ⟨13211668583261915286918509371310469504570196607631360000000000000000, 49389514810768889990350992055035171204882140508839918881367654400000, 801966952428427707285698476025271405065669009313378178620665215582208⟩
  let c : Step := ⟨1699203376927016753157654867463446064274109160112316847837081562386250, ⟨13221910186814831500319221394078927232868313039110144000000000000000, 49424021939364127608503477261450861155661817706946953712773365760000, 801893835572057421301676488098390434330315396225477344052063615582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 66) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift33 hm) (v := (1213/360)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node60 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/400) ≤ (16213124948926888002527561820316989080156774522590413606735859892/25153744566927953662595019465072903566457779452512614337158203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/400))/(9/10) = (139/72) by norm_num,
    show ((477/200 : ℝ)+(259/400))/(9/10) = (1213/360) by norm_num]
  linarith only [left60,right60]

private theorem left61 : conjugate Profile.A validA (6913/3600) ≤ (12017305414565557882999300700521895831953138256095788277/21075715192659888736087957351433551350799757812500000000) := by
  let k : Knot := ⟨246453947897375759274734115900166773765873807105458176000000000000000, 608972770225736518412281332663966452940098669317932197923038167040000, 457051626147361562564889040219147970541770610356330096994758015582208⟩
  let c : Step := ⟨167819282789600303621769605930563034798826178101276383725713215340000, ⟨246617813554222418689145508264462097418643670009118720000000000000000, 609287401936853946092333653852560590326771136057703953689529548800000, 456936085714120828540989575074599805280147320076786086370553215582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 56) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (6913/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right61 : conjugate Profile.A validA (12167/3600) ≤ (2175216912364637280237247328958362355668948186270745701/109236358527698407785607184285775988472884493774414062500) := by
  let k : Knot := ⟨12873695666015680244695012619951364470732354368831488000000000000000, 48249000500749645513917774105419761980118231118148132452979179520000, 804409141202272346111435897003829069925946977876532852979346815582208⟩
  let c : Step := ⟨1739629443184971734919674261912963552090450930731925397913151844711875, ⟨12883937269568596458095724642719822199030470800310272000000000000000, 48283612679495734610063539971213362459804665720542470964384890880000, 804334284809057715969764943160532287049415032626274803624390015582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 33) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift33 hm) (v := (12167/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node61 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2627/4000) ≤ (268799238734065798211665936466906408611996870123421716665801321431/409956484261307936319152756103018007320321451244725764843750000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2627/4000))/(9/10) = (6913/3600) by norm_num,
    show ((477/200 : ℝ)+(2627/4000))/(9/10) = (12167/3600) by norm_num]
  linarith only [left61,right61]

private theorem left62 : conjugate Profile.A validA (13789/7200) ≤ (3025790475987236686485632786180998135890479463853536913/5257335224876706483062446913604823858776292419433593750) := by
  let k : Knot := ⟨248092604465842353418848039543120010293572436142063616000000000000000, 612115510216101860566388320860442371359924112022500747715951984640000, 455897372006624471097216777931639179862869693208997611625721215582208⟩
  let c : Step := ⟨167450018897690618400397184675553657180637384874557179255061081765625, ⟨248256470122689012833259431907415333946342299045724160000000000000000, 612429347332377275416490328478715041139812673301708502714443366400000, 455782085804657653878174554445954216126457526767415056325881215582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 66) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (13789/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right62 : conjugate Profile.A validA (24371/7200) ≤ (4343460785786684067823181989608094638786776423269225777/221190070497662912609693003759857669359355233398437500000) := by
  let k : Knot := ⟨12699588405616104616882908232887583089664375033692160000000000000000, 47660098547409600264491287528706330230271742266057772191082086400000, 805690044799609190706555501752519063130687561861110175869382015582208⟩
  let c : Step := ⟨1761266872880632506727408999611658902812750566149467004757541368842500, ⟨12709830009169020830283620255656040817962491465170944000000000000000, 47694765823507495559262894413118389561154812999855870318487797760000, 805614257346074905996996519403829817885271589540726810480684415582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift33 hm) (v := (24371/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node62 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5291/8000) ≤ (273873955070850643912296076585439691601837777617739705043142716161/414142229711918382359820989676871032954636431794987653808593750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5291/8000))/(9/10) = (13789/7200) by norm_num,
    show ((477/200 : ℝ)+(5291/8000))/(9/10) = (24371/7200) by norm_num]
  linarith only [left62,right62]

private theorem left63 : conjugate Profile.A validA (191/100) ≤ (150463270347698736923803917983940147937474069302069917/259011017362390803256037950470268123503224609375000000) := by
  let k : Knot := ⟨249895126691155606977373355550368570474040928082329600000000000000000, 615563356307747433580559434035690803965794957698868869211357184000000, 454630587332021491255247561441950930437584529758535464600415615582208⟩
  let c : Step := ⟨167056276119325416720943406050746618928389667260648657942052787665000, ⟨250058992348002266391784747914663894126810790985990144000000000000000, 615876321359817343025804684397630537916184038785232848209848565760000, 454515572214583468988929244664662231584619810446898941949586815582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 77) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (191/100)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right63 : conjugate Profile.A validA (339/100) ≤ (53505951537198147843247180583177155258844847066132417/2763139007200501094198448506207863324451444335937500000) := by
  let k : Knot := ⟨12535722748769445202471515868592259436894512130031616000000000000000, 47104976816987578288597897202098777911193821125622169512590704640000, 806910256728033927311883860143302308348353317882903222685740415582208⟩
  let c : Step := ⟨1782162464143856570815130744814549703191644916956352100086518369142500, ⟨12545964352322361415872227891360717165192628561510400000000000000000, 47139696579556731892428801420780312475328314767258764407996416000000, 806833570135546700785847773995363598769687071768427606341266815582208⟩⟩
  have hm : InCell k c Cells.A.Block033.start Cells.A.Block033.steps := mem_of_lookup (i := 0) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift33 hm) (v := (339/100)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node63 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/500) ≤ (860626444737350559265612818885095898155247231752029329481031431/1290340201333015481580272376747916365903266785516852148437500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/500))/(9/10) = (191/100) by norm_num,
    show ((477/200 : ℝ)+(333/500))/(9/10) = (339/100) by norm_num]
  linarith only [left63,right63]

end SpencerDiscrepancy.WallData.A
