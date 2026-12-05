import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left24 : conjugate Profile.A validA (1023/400) ≤ (82351505595236386169810240849586397972604933634882417/532240554629111435281081587917587293953362304687500000) := by
  let k : Knot := ⟨83079888021256323106575928697729091954320492155895808000000000000000, 249303218651334900260081842996662668457235121707168328747130552320000, 608774035976638670786328968672695313416253220178474193994591615582208⟩
  let c : Step := ⟨343283177532255614801813922424902040857043145447967631472221581672500, ⟨83161820849679652813781624879876753780705423607726080000000000000000, 249512763072781011988002830366576165548396037970806084262376243200000, 608655863957318163560004770451868787423277399157208835402182015582208⟩⟩
  have hm : InCell k c Cells.A.Block054.start Cells.A.Block054.steps := mem_of_lookup (i := 102) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift54 hm) (v := (1023/400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right24 : conjugate Profile.A validA (1097/400) ≤ (36744712942123026700982264997814765564675889655917771/364304466552821978990970088769065101895626098632812500) := by
  let k : Knot := ⟨56820416511579151947150302319403476597949961844293632000000000000000, 179836342184578452596633262212555833445350104110171635422886625280000, 652790808159326943124542842091943926339110969505643965583404415582208⟩
  let c : Step := ⟨469936361593464355281539604643010604168860117229861318913769268704375, ⟨56861382925790816800753150410477307511142427570208768000000000000000, 179948693784999799740021553289062040361740844930532921884509470720000, 652709922563357979992613402401282142222163978503471967794834815582208⟩⟩
  have hm : InCell k c Cells.A.Block049.start Cells.A.Block049.steps := mem_of_lookup (i := 115) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift49 hm) (v := (1097/400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node24 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/4000) ≤ (794227505977105708510152847298374587976711928422904551981788791/2796698841791943768859388716184833235607680162909912988281250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/4000))/(9/10) = (1023/400) by norm_num,
    show ((477/200 : ℝ)+(333/4000))/(9/10) = (1097/400) by norm_num]
  linarith only [left24,right24]

private theorem left25 : conjugate Profile.A validA (917/360) ≤ (6714978942301209027468100158846007846732235128012975777/42405298076465810911300449310037475575167713867187500000) := by
  let k : Knot := ⟨84800477418146246957895548522829990308404052644331520000000000000000, 253695154785173919132682313308158049175695898939363529799290060800000, 606311916320990138110182879049622682670308318977617770083986815582208⟩
  let c : Step := ⟨337660034054273609674036193845966903806365082700849907059894101692500, ⟨84882410246569576665101244704977652134788984096161792000000000000000, 253903851978159951362241258813935747525986444285152836290535751680000, 606195680016156134190738977703000749208164378415155541682630015582208⟩⟩
  have hm : InCell k c Cells.A.Block054.start Cells.A.Block054.steps := mem_of_lookup (i := 123) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift54 hm) (v := (917/360)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right25 : conjugate Profile.A validA (991/360) ≤ (5917593366791659870980538746140468280164816368615319527/60117020958762217625916676376198102412389875488281250000) := by
  let k : Knot := ⟨55591424085229206339064859587188549202175990066839552000000000000000, 176459279960660337087779629067583856759251028622102953382201262080000, 655240578163224263661914714624408133103105517002052821245177215582208⟩
  let c : Step := ⟨478692905484911096164774230474789343684711009571129616049591023118750, ⟨55632390499440871192667707678262380115368455792754688000000000000000, 176572053086565559996982953474916929167401224405767164131824107520000, 655158185388136650470563417089364718686104172058447612927225215582208⟩⟩
  have hm : InCell k c Cells.A.Block049.start Cells.A.Block049.steps := mem_of_lookup (i := 85) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift49 hm) (v := (991/360)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node25 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/400) ≤ (32379953052349205066276421157666398667015773429153414561190290493/113486918841840576371850792093381501583148678370719828613281250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/400))/(9/10) = (917/360) by norm_num,
    show ((477/200 : ℝ)+(37/400))/(9/10) = (991/360) by norm_num]
  linarith only [left25,right25]

private theorem left26 : conjugate Profile.A validA (9133/3600) ≤ (120748712139649800442665604617226414137077371149555092/745118328942959450396490270000596192171646148681640625) := by
  let k : Knot := ⟨86521066815036170809215168347930888662487613132767232000000000000000, 258069437254280505990191474889448096669653543909326765155449569280000, 603889684704097922451392146599862028625795484613022106338143615582208⟩
  let c : Step := ⟨332255985391565745366106792063339176425388739135026885543806654688125, ⟨86602999643459500516420864530078550488872544584597504000000000000000, 258277300936908739423157168930519899806970942229118509790695260160000, 603775308692411893923434045623584315879582446880146260470214015582208⟩⟩
  have hm : InCell k c Cells.A.Block055.start Cells.A.Block055.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift55 hm) (v := (9133/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right26 : conjugate Profile.A validA (9947/3600) ≤ (1470319993182250945734993886273655503734636144216036913/15306421768130499752825210296437015247413011169433593750) := by
  let k : Knot := ⟨54403398073090925584582264946047452719594484015300608000000000000000, 173182652188384197504110588844464980439504507295143022507138744320000, 657652607538141159811573814872818053576902120218468543972191615582208⟩
  let c : Step := ⟨487520864601055260741347715346912793523688965328995514631589601765625, ⟨54444364487302590438185113037121283632786949741215744000000000000000, 173295840342786384382319634121064808534375012143041143528761589760000, 657568695291923715894447194191204816678154621403254159393631615582208⟩⟩
  have hm : InCell k c Cells.A.Block049.start Cells.A.Block049.steps := mem_of_lookup (i := 56) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift49 hm) (v := (9947/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node26 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/4000) ≤ (2329769677405035592036971807184290040900847621623439171978093419/8123573960140136991581326583010660872244155144758208770751953125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/4000))/(9/10) = (9133/3600) by norm_num,
    show ((477/200 : ℝ)+(407/4000))/(9/10) = (9947/3600) by norm_num]
  linarith only [left26,right26]

private theorem left27 : conjugate Profile.A validA (379/150) ≤ (378122979369019265932510635506260209441923279043884939/2280191858056046312105106441894890160979925903320312500) := by
  let k : Knot := ⟨88323589040349424367740484355179448842956105073033216000000000000000, 262633392149786631545685720315152835294331425493131070202854768640000, 601393213685238721959935146979169455283442982086104255854226815582208⟩
  let c : Step := ⟨326816094134190935406981479820951853640829816188598171713938141694375, ⟨88405521868772754074946180537327110669341036524863488000000000000000, 262840396767961828422549360923378358785012593929929896310100459520000, 601280710305178248551137052031741795966040397940225647762681215582208⟩⟩
  have hm : InCell k c Cells.A.Block055.start Cells.A.Block055.steps := mem_of_lookup (i := 38) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift55 hm) (v := (379/150)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right27 : conjugate Profile.A validA (208/75) ≤ (162427624898724284155021739945384262725748361076434657/1732837794274401090551963657001212661081337829589843750) := by
  let k : Knot := ⟨53215372060952644830099670304906356237012977963761664000000000000000, 169893873185860982950675558057004819313478882844536512944076226560000, 660109674316125237406467139546331917106398503198359615311916415582208⟩
  let c : Step := ⟨496729499048098543695487604019687480296305007511933180820114082745625, ⟨53256338475164309683702518395980187150205443689676800000000000000000, 170007484114973438699936179828193020404147071702145545453699072000000, 660024177076818976549921951708746960544181024298497919134150015582208⟩⟩
  have hm : InCell k c Cells.A.Block049.start Cells.A.Block049.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift49 hm) (v := (208/75)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node27 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/1000) ≤ (1217507271460484135372101627669910331720387918357334317599387107/4221519282547451202082651396180201555023834441136621911621093750) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/1000))/(9/10) = (379/150) by norm_num,
    show ((477/200 : ℝ)+(111/1000))/(9/10) = (208/75) by norm_num]
  linarith only [left27,right27]

private theorem left28 : conjugate Profile.A validA (9059/3600) ≤ (1713249362217319560089510293523010363383768229272286913/10096779313521843135459167918777655153750538513183593750) := by
  let k : Knot := ⟨90126111265662677926265800362428009023424597013299200000000000000000, 267178594603821131108999908656624544644087327713130273170259968000000, 598937160205186525823717361717318767445769446476291525867154815582208⟩
  let c : Step := ⟨321589895743179338823944377917794746511289042696849721110568409805625, ⟨90208044094086007633471496544575670849809528465129472000000000000000, 267384754058241076114574155582109677382712405846579445773505658880000, 598826455894983407705994762898068511250686309229287707119660415582208⟩⟩
  have hm : InCell k c Cells.A.Block055.start Cells.A.Block055.steps := mem_of_lookup (i := 60) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift55 hm) (v := (9059/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right28 : conjugate Profile.A validA (10021/3600) ≤ (1454003343508703027269238952483858812661790726507443163/15897406872972365672633958887484767065192345642089843750) := by
  let k : Knot := ⟨52027346048814364075617075663765259754431471912222720000000000000000, 166592713298620460362365325903087488224709513807972889525013708800000, 662613743216726327947371355463620198424364199028886165917740415582208⟩
  let c : Step := ⟨506344177694304876021142457052545003429703695636945467723643866820625, ⟨52068312463026028929219923754839090667623937638137856000000000000000, 166706755086448861980619924454657750503953050866341545714636554240000, 662526591095874592575805613239481653347536062913907525659078015582208⟩⟩
  have hm : InCell k c Cells.A.Block048.start Cells.A.Block048.steps := mem_of_lookup (i := 126) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift48 hm) (v := (10021/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node28 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/4000) ≤ (16586915207208463399734100053788956710672051965776219471962929716/57164626979729557393664829787525781150991180275014813421630859375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/4000))/(9/10) = (9059/3600) by norm_num,
    show ((477/200 : ℝ)+(481/4000))/(9/10) = (10021/3600) by norm_num]
  linarith only [left28,right28]

private theorem left29 : conjugate Profile.A validA (4511/1800) ≤ (3451111389772676275149092302841460584625108698376214451/19878046120670674789798339400205190649290758911132812500) := by
  let k : Knot := ⟨91928633490975931484791116369676569203893088953565184000000000000000, 271705344692664633129909799833404305565196944088083769385665167360000, 596519950421679969839109579052775487769637898839311640616185215582208⟩
  let c : Step := ⟨316565242292832017802830543404395794043037885031131977124455900794375, ⟨92010566319399261191996812551824231030278020405395456000000000000000, 271910672342966424532136776430242661660607357433762729636910858240000, 596410975801375674406066349011348159422571696644800451789663615582208⟩⟩
  have hm : InCell k c Cells.A.Block055.start Cells.A.Block055.steps := mem_of_lookup (i := 82) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift55 hm) (v := (4511/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right29 : conjugate Profile.A validA (5029/1800) ≤ (5779292329188310889930097693636092989294415195747350777/64762710267228112584642377553796903801114344726562500000) := by
  let k : Knot := ⟨50921252865099413028340177204771825098234897312514048000000000000000, 163507879628531248342215864661688424432252703550789413941196881920000, 664989209111702246305272271878795954590939857297392684057439615582208⟩
  let c : Step := ⟨515685066400123467176887901600317634354491093634528167250411894317500, ⟨50962219279311077881943025295845656011427363038429184000000000000000, 163622330143940948381297785827450906732633481342428479346819727360000, 664900449234116624689118694565468820358002594262514018737401215582208⟩⟩
  have hm : InCell k c Cells.A.Block048.start Cells.A.Block048.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift48 hm) (v := (5029/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node29 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/2000) ≤ (66950836188382726167852876522943651849048700201776561925901560303/229238170601405396993532432493588723219922190440033858496093750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/2000))/(9/10) = (4511/1800) by norm_num,
    show ((477/200 : ℝ)+(259/2000))/(9/10) = (5029/1800) by norm_num]
  linarith only [left29,right29]

private theorem left30 : conjugate Profile.A validA (2237/900) ≤ (30185630078005197325117838393489433445988736559456186/166113738491299034019977004743767157669287078857421875) := by
  let k : Knot := ⟨95615610770025768309047444566321351391215004285927424000000000000000, 280908332936143610024805640291005616685786694332984421331721256960000, 591690494820178987441806394752553409274616570812654317185478015582208⟩
  let c : Step := ⟨306869041570544036441456327061538576549920756017317467739022532658125, ⟨95697543598449098016253140748469013217599935737757696000000000000000, 281111998666085912327875778042948329586359693557944521294966947840000, 591584858026176949618857705926046047173536988557253775908089215582208⟩⟩
  have hm : InCell k c Cells.A.Block055.start Cells.A.Block055.steps := mem_of_lookup (i := 127) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift55 hm) (v := (2237/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right30 : conjugate Profile.A validA (2533/900) ≤ (2856522190313437688798440021944172313704552051066058201/33631517058631861319527824664576554956921522094726562500) := by
  let k : Knot := ⟨48709066497669510933786380286784955785841748113096704000000000000000, 157304576456638221860937130178558856294503231512734752053563228160000, 669875157147475733378691034435391655350199389004349309325356415582208⟩
  let c : Step := ⟨535594357801102573165818694480769492303734079900989065640377625366875, ⟨48750032911881175787389228377858786699034213839011840000000000000000, 157419867648066877777513483226649466062719641237537648755186073600000, 669782970476324218128512816680120043696008864540674315024018815582208⟩⟩
  have hm : InCell k c Cells.A.Block048.start Cells.A.Block048.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift48 hm) (v := (2533/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node30 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/250) ≤ (78598115284625748032164057337216445252760960369945836453304999/265282723436057184438539409024328125582642503084170407714843750) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/250))/(9/10) = (2237/900) by norm_num,
    show ((477/200 : ℝ)+(37/250))/(9/10) = (2533/900) by norm_num]
  linarith only [left30,right30]

private theorem left31 : conjugate Profile.A validA (493/200) ≤ (10956260970064951613685297873539324328539024165248974/57619983225626804039047945074190537259707611083984375) := by
  let k : Knot := ⟨99548386534345594254920861309409119057691713973780480000000000000000, 290643698904673269755627938441031365045674504723467903727514419200000, 586698317816365659904974631395811731841431339248923968304786815582208⟩
  let c : Step := ⟨297308737697855257631029285509016546591546242454551318428145204198125, ⟨99630319362768923962126557491556780884076645425610752000000000000000, 290845646690885081619532600724753309089120973372117141866760110080000, 586595972067447959614834956370292193757827129364385699021663615582208⟩⟩
  have hm : InCell k c Cells.A.Block056.start Cells.A.Block056.steps := mem_of_lookup (i := 47) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift56 hm) (v := (493/200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right31 : conjugate Profile.A validA (567/200) ≤ (69733119183681497925574956048582577519563972608319917/862803995365015176193512754107709659757478515625000000) := by
  let k : Knot := ⟨46578812958662938546438279550945748299833530365509632000000000000000, 151287288540931428815957077135333374056244847645574984881175265280000, 674762824278365728363185032480669648780777788195844377048722815582208⟩
  let c : Step := ⟨556489156153881245954559900783318072274679928251168621875786746535000, ⟨46619779372874603400041127642019579213025996091424768000000000000000, 151403420689672217911315704511490996148359196555688249326798110720000, 674667041187878443805676399901114871765181437905559143557574015582208⟩⟩
  have hm : InCell k c Cells.A.Block047.start Cells.A.Block047.steps := mem_of_lookup (i := 121) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift47 hm) (v := (567/200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node31 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/2000) ≤ (863564245326424597500806312521832664233040778944394371430996081/2868259957530530854949352187208493258965944325385081445312500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/2000))/(9/10) = (493/200) by norm_num,
    show ((477/200 : ℝ)+(333/2000))/(9/10) = (567/200) by norm_num]
  linarith only [left31,right31]

end SpencerDiscrepancy.WallData.A
