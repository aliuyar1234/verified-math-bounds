import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left8 : conjugate Profile.A validA (6323/2400) ≤ (352703827281616454218744400257109064603851766110291189/2717658300000357679431926448163673709473510375976562500) := by
  let k : Knot := ⟨71158661485661850708147134195244296215312965914591232000000000000000, 218362941488823713850938910271190088149988283412341558558882529280000, 627072016104913156745912188183408254260020437215648811244793215582208⟩
  let c : Step := ⟨389517429272239419327437480974554760265397112080747282321636361961875, ⟨71199627899873515561749982286318127128505431640506368000000000000000, 218470867553801299929261371039983371887167621747113238620505374720000, 627004972241143706083557574194219125346468028172514424236486015582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (6323/2400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right8 : conjugate Profile.A validA (6397/2400) ≤ (346154578392181311880772861687705281473479027529041189/2864373971556625018746436035711800069971022094726562500) := by
  let k : Knot := ⟨66775255165013711372642388450344388503719133241671680000000000000000, 206747008000490768362183671449998434307231239355317650013238067200000, 634437175260640097207558507371103428488630089262251062883986815582208⟩
  let c : Step := ⟨410545941656794884085758159860720359540128775747633759724032005581875, ⟨66816221579225376226245236541418219416911598967586816000000000000000, 206856201447514829899939856340028512771285717880098362778860912640000, 634366511962633214797309772013151077877377057884405793532358015582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 102) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (6397/2400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node8 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/8000) ≤ (347413526893407887024171887882063612461678636446564413980025843/1247542367174643029917555214356165986826744198386263162841796875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/8000))/(9/10) = (6323/2400) by norm_num,
    show ((477/200 : ℝ)+(111/8000))/(9/10) = (6397/2400) by norm_num]
  linarith only [left8,right8]

private theorem left9 : conjugate Profile.A validA (37901/14400) ≤ (6359223609088368703709380359102596523805248839248132027/48710063301928622929779220123666998199523450683593750000) := by
  let k : Knot := ⟨71527359213566834390572767014908774434045157447827456000000000000000, 219333861204598214424020282952934434944236890574961326665488138240000, 626469762566654770192268690364343741428875833598346442392415615582208⟩
  let c : Step := ⟨387862894010479335246596294074962940855610480896636041936297577326250, ⟨71568325627778499244175615105982605347237623173742592000000000000000, 219441683634013452724539623140479576488660609513124416903110983680000, 626403003482020616367588071645713501607290066218818683775430015582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (37901/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right9 : conjugate Profile.A validA (38419/14400) ≤ (3111118455767499140377064092945152228139865962211370701/25898139467843053051986110632560937115253433227539062500) := by
  let k : Knot := ⟨66406557437108727690216755630679910284986941708435456000000000000000, 205763718775732074329869844727543086854974893761780176178632458240000, 635074770193494864765814393901079046620400176306145170375519615582208⟩
  let c : Step := ⟨412437457172711315765583763993066997813465967539769072595027547421875, ⟨66447523851320392543819603721753741198179407434350592000000000000000, 205873021937780240145546360958122784569723580280625686640255303680000, 635003781327235994661018376971765339592584707259698536596319615582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 93) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (38419/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node9 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/16000) ≤ (20856151421685711195901770392221287702360313358716150533555468943/74877998875255730639132872267108418100862067187838421630859375000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/16000))/(9/10) = (37901/14400) by norm_num,
    show ((477/200 : ℝ)+(259/16000))/(9/10) = (38419/14400) by norm_num]
  linarith only [left9,right9]

private theorem left10 : conjugate Profile.A validA (4733/1800) ≤ (289542126243267280315312423226110606048116773688036541/2204743136826240406317837338743010346680601928710937500) := by
  let k : Knot := ⟨71896056941471818072998399834573252652777348981063680000000000000000, 220303849959336767413625297053782249073345466887700408180093747200000, 625870060651095609768230048730476451816536954617413156134137215582208⟩
  let c : Step := ⟨386224855890031453973231839683374452109950249724853893170031513339375, ⟨71937023355683482926601247925647083565969814706978816000000000000000, 220411569192131400952826326130359738975743289086487558833716592640000, 625803583506103545026251361492855021184956280288370831947410815582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (4733/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right10 : conjugate Profile.A validA (4807/1800) ≤ (6210653907492938924406071025475282744506285458437975777/52009590470619062005039113323940722235149041992187500000) := by
  let k : Knot := ⟨66078826123415408861393970902089262979447215901114368000000000000000, 204888852968651629765852526056506785604600959646649695045649694720000, 635643994866196192982219316423707872398725921484002026511609215582208⟩
  let c : Step := ⟨414135989748045454285928174072992098160332957964013797618443666292500, ⟨66119792537627073714996818993163093892639681627029504000000000000000, 204998254080671583394486120413482410154821681516651171459272540160000, 635572713647970425174246081024991091247422163135360104429202815582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 85) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (4807/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node10 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/2000) ≤ (5688682830879939615333889462002344257765929010854888103246269757/20418773807869234723844458745530361450479471867113568652343750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/2000))/(9/10) = (4733/1800) by norm_num,
    show ((477/200 : ℝ)+(37/2000))/(9/10) = (4807/1800) by norm_num]
  linarith only [left10,right10]

private theorem left11 : conjugate Profile.A validA (4203/1600) ≤ (9846878841071717477798042880886766211631752631264599/74538079852689073175821505629355255180114105224609375) := by
  let k : Knot := ⟨72264754669376801755424032654237730871509540514299904000000000000000, 221272911686003344040608606944893791823988521754526520478699356160000, 625272884972176112454154240039403511604783804798220866084089215582208⟩
  let c : Step := ⟨384603069817777694449035749009662194125644802487777410325963315473125, ⟨72305721083588466609026880745311561784702006240215040000000000000000, 221380528156753289683050961995092333607763317179991828444322201600000, 625206686969518434448886235754119526843675625791733670429535615582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 108) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (4203/1600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right11 : conjugate Profile.A validA (4277/1600) ≤ (76573106716125733931851875426632381335736863264569917/645086817584861460620791813324738093571294921875000000) := by
  let k : Knot := ⟨65710128395510425178968338082424784760715024367878144000000000000000, 203903689954670655132012231975383347687810444756969623067044085760000, 636287184539626766273429293426800672887069320299082535643590015582208⟩
  let c : Step := ⟨416066477081995543375194172557962457590964426427318323597113121245000, ⟨65751094809722090032571186173498615673907490093793280000000000000000, 204013201744105961813261811290716806349905000200808538456666931200000, 636215571045307300123837796813945197099022684350238532440108415582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 76) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (4277/1600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node11 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/16000) ≤ (773085231135719885985679529744349610912375968018154896084478553/2774147847340650368191244007716983395118685008827675585937500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/16000))/(9/10) = (4203/1600) by norm_num,
    show ((477/200 : ℝ)+(333/16000))/(9/10) = (4277/1600) by norm_num]
  linarith only [left11,right11]

private theorem left12 : conjugate Profile.A validA (3779/1440) ≤ (3194406786602832306005286764118631528147245099330120701/24038364613791448797230848677576755257016460571289062500) := by
  let k : Knot := ⟨72674418811493450291452513564976040003434197773451264000000000000000, 222348564417509294387706357379883954340009253745301083398927810560000, 624612288903863006201908023459587123028113355968843875540217215582208⟩
  let c : Step := ⟨382819854229796993513389725781615448587616305498425191706695365521875, ⟨72715385225705115145055361656049870916626663499366400000000000000000, 222456067212668173134540789645618807843960693283956746308550656000000, 624546397828839286730430356527984718298898230747177988316409215582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 118) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (3779/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right12 : conjugate Profile.A validA (3853/1440) ≤ (773890837357971563266264437844759101615030857975010644/6558720199226268508543136031446386178611501556396484375) := by
  let k : Knot := ⟨65382397081817106350145553353834137455175298560557056000000000000000, 203027151244847740294120509761675135547190190025016079406061322240000, 636861433425807500716426394039553852156314580176320092259167615582208⟩
  let c : Step := ⟨417800187482189654981687262280681728679019652329018700595890134168125, ⟨65423363496028771203748401444907968368367764286472192000000000000000, 203136761848502977627423596061330173092901555746080360299684167680000, 636789521524702737532750807077007023081863920715965042921516415582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 68) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (3853/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node12 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/1600) ≤ (3478217976249240175717984087912517639291629445819300641298900921/12477561778383402226632429845701999563380080032029583801269531250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/1600))/(9/10) = (3779/1440) by norm_num,
    show ((477/200 : ℝ)+(37/1600))/(9/10) = (3853/1440) by norm_num]
  linarith only [left12,right12]

private theorem left13 : conjugate Profile.A validA (37753/14400) ≤ (6399968401547429294996164739400786258733055580844225777/47877266441953668653452115664380045994396577148437500000) := by
  let k : Knot := ⟨73043116539398433973878146384640518222166389306687488000000000000000, 223315681825637501515151760144031163454567660637788111409533419520000, 624020364708836419853906195340995549517955159205622325841964415582208⟩
  let c : Step := ⟨381231594883837953627368728874875620685860617351188816890535223962500, ⟨73084082953610098827480994475714349135358855032602624000000000000000, 223423082762142148265974764614735972783759588339419583855156264960000, 623954747005516297789685036836583563796909297398647594815532415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 127) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (37753/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right13 : conjugate Profile.A validA (38567/14400) ≤ (1545803046768242802548862059766709947660913306385568163/13179312694088043320395913496933558420142175720214843750) := by
  let k : Knot := ⟨65013699353912122667719920534169659236443107027320832000000000000000, 202040097902468945506410579228907657301734408649875015427455713280000, 637510333749595199041229136403562705014798500829869802446073215582208⟩
  let c : Step := ⟨419770865902006797825633448363873612001652931238152424068525882000625, ⟨65054665768123787521322768625243490149635572753235968000000000000000, 202149820165863152429060302732583382996776187349911165505078558720000, 637438082654694259730854000021935377142329696905406020194348415582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 59) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (38567/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node13 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/16000) ≤ (62662866707317766288457630950476232022550854608929766894631315737/224719277033746294444371856356847464037361174715728813964843750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/16000))/(9/10) = (37753/14400) by norm_num,
    show ((477/200 : ℝ)+(407/16000))/(9/10) = (38567/14400) by norm_num]
  linarith only [left13,right13]

private theorem left14 : conjugate Profile.A validA (3143/1200) ≤ (64760282982023819951076756956864956860836862659364023/481613664204620503877714929951364086162957031250000000) := by
  let k : Knot := ⟨73411814267303417656303779204304996440898580839923712000000000000000, 224281884194548338408890709816764665050704780463111057244139028480000, 623430890144785807652152843762658818695116756545884546220895615582208⟩
  let c : Step := ⟨379658855606823173702582990340391055888380870245420855685446535690000, ⟨73452780681515082509906627295378827354091046565838848000000000000000, 224389183693800121428566961666346501430871085430565487257761873920000, 623365543141850081860780371751981339763071724415794125606956415582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (3143/1200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right14 : conjugate Profile.A validA (3217/1200) ≤ (685801006485391490160214849258897624652762321959254253/5882170774598626721150938496684085500804437500000000000) := by
  let k : Knot := ⟨64685968040218803838897135805579011930903381219999744000000000000000, 201161871436531188162423820311097677555456373208816659734472949760000, 638089711484326516828342135235999736180814995395669412260294015582208⟩
  let c : Step := ⟨421540860869383908643641415057547192964922573591798470557287516320000, ⟨64726934454430468692499983896652842844095846945914880000000000000000, 201271693396386896450750219551669039862327863598641234004095795200000, 638017155737329040636231796940621888171539381313145751867436415582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (3217/1200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node14 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/4000) ≤ (39577060803655280995933051421937016651924613270332798647526943/141878694942882778802363452522426077458499183135131250000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/4000))/(9/10) = (3143/1200) by norm_num,
    show ((477/200 : ℝ)+(111/4000))/(9/10) = (3217/1200) by norm_num]
  linarith only [left14,right14]

private theorem left15 : conjugate Profile.A validA (18821/7200) ≤ (6431385817510576027160866860123723635977758089091100777/47269053294771609728866206976831486105531965820312500000) := by
  let k : Knot := ⟨74190176137325049874757892934707783791555429632311296000000000000000, 226318656755108337277466003255888810853176409609420348654973091840000, 622194381250985101180261051801760653601569671826845135251910015582208⟩
  let c : Step := ⟨376388585134928129295684177068500684632501021261126737304173277047500, ⟨74231142551536714728360741025781614704747895358226432000000000000000, 226425743474497725578603293316038709876886058913463283756595937280000, 622129597128042747265364296688344856402375473630625827839225215582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (18821/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right15 : conjugate Profile.A validA (19339/7200) ≤ (6153909712476723505231106605440107340651920694471569527/53419221241507947741183410816596097909645160644531250000) := by
  let k : Knot := ⟨63989538998620501327648718257323886406631463879442432000000000000000, 199292981495718854111660180544323979191036098826719946238884577280000, 639329056545981122013891435814893539246663986151962396777721215582208⟩
  let c : Step := ⟨425360435647329236241984166140225735605834232008949882618142377908750, ⟨64030505412832166181251566348397717319823929605357568000000000000000, 199403016715462388911338366765903141959869440205808236860507422720000, 639255843372558470842205135410425283673591014896749684697542015582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 34) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (19339/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node15 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/8000) ≤ (697380824027176170946565142233693074193592831082444147909247989/2497987014700629217025050977207882447897405094989924433593750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/8000))/(9/10) = (18821/7200) by norm_num,
    show ((477/200 : ℝ)+(259/8000))/(9/10) = (19339/7200) by norm_num]
  linarith only [left15,right15]

end SpencerDiscrepancy.WallData.A
