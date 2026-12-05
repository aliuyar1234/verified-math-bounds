import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left0 : conjugate Profile.A validA (53/20) ≤ (25878650226929011977594673525508869331839645707981639/206625017693066951429846149552604607922167968750000000) := by
  let k : Knot := ⟨68946475118231948613593337277257426902919816715173888000000000000000, 212517647697354189268101671770464775998998389761341750815248875520000, 630740592426481600035752115570742807644161547005071041368108415582208⟩
  let c : Step := ⟨399805456467493258334334400240665003178132022951590493589055281750000, ⟨68987441532443613467196185368331257816112282441089024000000000000000, 212626205046461150082354091832562660813137447258005082460871720960000, 630671777784200328465228339340473079919589490570768954036268415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (53/20)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right0 : conjugate Profile.A validA (53/20) ≤ (25878650226929011977594673525508869331839645707981639/206625017693066951429846149552604607922167968750000000) := by
  let k : Knot := ⟨68946475118231948613593337277257426902919816715173888000000000000000, 212517647697354189268101671770464775998998389761341750815248875520000, 630740592426481600035752115570742807644161547005071041368108415582208⟩
  let c : Step := ⟨399805456467493258334334400240665003178132022951590493589055281750000, ⟨68987441532443613467196185368331257816112282441089024000000000000000, 212626205046461150082354091832562660813137447258005082460871720960000, 630671777784200328465228339340473079919589490570768954036268415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (53/20)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node0 : wallDual (conjugate Profile.A validA) (477/200) (9/10) 0 ≤ (2875405580769890219732741502834318814648849523109071/10331250884653347571492307477630230396108398437500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-0)/(9/10) = (53/20) by norm_num,
    show ((477/200 : ℝ)+0)/(9/10) = (53/20) by norm_num]
  linarith only [left0,right0]

private theorem left1 : conjugate Profile.A validA (76283/28800) ≤ (3147428222234608268382447200702801388408619381675433201/25055709524201336809003345232558110168889621704101562500) := by
  let k : Knot := ⟨69110340775078608028004729641552750555689679618834432000000000000000, 212951806068090048789070330438166693198529729692554349333740257280000, 630465536467301148507966812376731961356106719375107920210374015582208⟩
  let c : Step := ⟨399021448496367679975168410668371567494407580378525538724443649176875, ⟨69151307189290272881607577732626581468882145344749568000000000000000, 213060316086091140595970315237098455483268752889374760531363102720000, 630396856768721134448282453097946096797776342829367578674015615582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 31) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (76283/28800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right1 : conjugate Profile.A validA (76357/28800) ≤ (1571324345134407671432550219079428026636325681169161913/12583398874017247265295085810214771432640192810058593750) := by
  let k : Knot := ⟨68741643047173624345579096821888272336957488085598208000000000000000, 211974683125535989517749959760263037935048196447837887979134648320000, 631085173920000972960625336211350064499856340783957220816530815582208⟩
  let c : Step := ⟨400790569580006529364587227951729902597450150234714267383658388385625, ⟨68782609461385289199181944912962103250149953811513344000000000000000, 212083299769526984177693901486242232964308738935604719912757493760000, 631016189719737568891227026673119172722758930684596236508409215582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 22) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (76357/28800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node1 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/32000) ≤ (1250059793992057387190356570130428137245766862343058369378781439/4491411850654784316826108631851226799660306600032034771972656250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/32000))/(9/10) = (76283/28800) by norm_num,
    show ((477/200 : ℝ)+(37/32000))/(9/10) = (76357/28800) by norm_num]
  linarith only [left1,right1]

private theorem left2 : conjugate Profile.A validA (38123/14400) ≤ (6298155557858046624126232671323117440210038128355944527/49988979467273031748319593032426757697581041503906250000) := by
  let k : Knot := ⟨69315172846136932296018970096921905121652008248410112000000000000000, 213494238033162463521103649113264973372854191017424530249854484480000, 630122473976853379628272250321516385853303529170236778038111615582208⟩
  let c : Step := ⟨398046500671233290066715422445888507457957412923059458890339435173750, ⟨69356139260348597149621818187995736034844473974325248000000000000000, 213602689017580237746494523144814431385663776769060912775477329920000, 630053962086603002464505077576670380050908337096607013199097215582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 36) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (38123/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right2 : conjugate Profile.A validA (38197/14400) ≤ (6279023973208367894071058776314686917179362632828600777/50433085008997562450061585088245956704818489257812500000) := by
  let k : Knot := ⟨68577777390326964931167704457592948684187625181937664000000000000000, 211540097725822068289854728242651675562098072677507387636643266560000, 631361451409464519071675855405481743234567084051765581241593215582208⟩
  let c : Step := ⟨401582773239627756170083177112963097328797414566653590493653087547500, ⟨68618743804538629784770552548666779597380090907852800000000000000000, 211648761911047712365798231210418291767809703473718027314266112000000, 631292330854855347884461258146245582755569328371919499956268415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 18) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (38197/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node2 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/16000) ≤ (335883064454128138153890593303679018222455093922149633382175273/1206799413459494534709234386985047876554618432251520605468750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/16000))/(9/10) = (38123/14400) by norm_num,
    show ((477/200 : ℝ)+(37/16000))/(9/10) = (38197/14400) by norm_num]
  linarith only [left2,right2]

private theorem left3 : conjugate Profile.A validA (25403/9600) ≤ (350253921488215560280084496303743397945102883339978689/2771751810427972838757256872801737814170489868164062500) := by
  let k : Knot := ⟨69479038502983591710430362461217228774421871152070656000000000000000, 213927971257381121457783829349906498291645246656634386496345866240000, 629848626939518916388130448052541665300597960690386318476127615582208⟩
  let c : Step := ⟨397270561857771956730673889757089904369587489818548995359620796506875, ⟨69520004917195256564033210552291059687614336877985792000000000000000, 214036375118653513144498953320230571971222450771602738045968711680000, 629780248604103814058576508382959050615675211644764431349394815582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 40) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (25403/9600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right3 : conjugate Profile.A validA (25477/9600) ≤ (697321611290747970835765364567365022652187243770973003/5617566431826150595282388015100681286151433105468750000) := by
  let k : Knot := ⟨68372945319268640663153464002223794118225296552361984000000000000000, 210996598181925379120020845790642055060067418400554643648529039360000, 631707567789888845293691750398673083343628422351709765662354815582208⟩
  let c : Step := ⟨402578211412866177911870528072347863489604735803570526231775312181250, ⟨68413911733480305516756312093297625031417762278277120000000000000000, 211105321926067337077061444120050917542816784845077971966151884800000, 631638275900144806846409831910379165365721558425645001504402815582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (25477/9600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node3 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/32000) ≤ (771706777413209945643903624841949029847067333015304390107145997/2772622744738341895526705500541795830622982891149457275390625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/32000))/(9/10) = (25403/9600) by norm_num,
    show ((477/200 : ℝ)+(111/32000))/(9/10) = (25477/9600) by norm_num]
  linarith only [left3,right3]

private theorem left4 : conjugate Profile.A validA (19043/7200) ≤ (6307953538444915996092333766042392492273307219514538277/49770349951067241747556616262709147827199019531250000000) := by
  let k : Knot := ⟨69683870574041915978444602916586383340384199781646336000000000000000, 214469872956625704407583644811577611118937813753844258932460093440000, 629507067813594910763392838895609992268899306814393542486470015582208⟩
  let c : Step := ⟨396305622685793858210205277750417801479291467777914604098127637070000, ⟨69724836988253580832047451007660214253576665507561472000000000000000, 214578218042926103126548006995878382360399121900282178482082938880000, 629438855563816881919204869198645432675310649705596134494252415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (19043/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right4 : conjugate Profile.A validA (19117/7200) ≤ (216196295973249432566854896738946962625187203012758863/1746849410536149162829231106512511432281126464843750000) := by
  let k : Knot := ⟨68209079662421981248742071637928470465455433648701440000000000000000, 210561583851087969302551436204576466923931968725071045578037657600000, 631985079616406810817280875963491321464233711759018029564767615582208⟩
  let c : Step := ⟨403378740108976733380675598939346514984093372645366432725044011011250, ⟨68250046076633646102344919729002301378647899374616576000000000000000, 210670355348795746643176448953297015552805277472498071303660503040000, 631915649939409077848085217663083833502310258868426013596921215582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (19117/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node4 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/8000) ≤ (215455629856280221042394417208328322134967679109589039403431869/774077405697592643735293509320306584846730331842218828125000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/8000))/(9/10) = (19043/7200) by norm_num,
    show ((477/200 : ℝ)+(37/8000))/(9/10) = (19117/7200) by norm_num]
  linarith only [left4,right4]

private theorem left5 : conjugate Profile.A validA (12683/4800) ≤ (41293495973813967159288380477499582394014835478991059/323882064949798017652634451305492858974595214843750000) := by
  let k : Knot := ⟨70052568301946899660870235736250861559116391314882560000000000000000, 215444556647703506283290472766627905450502325988951491999065702400000, 628894346124211171030625576528098238000034715370963262115884415582208⟩
  let c : Step := ⟨394582545302406926257475880074384992938309738986981847734575224386250, ⟨70093534716158564514473083827324692472308857040797696000000000000000, 215552796297675351303157188838339699287750829387548694748688547840000, 628826430451060205708997021184811535243388111728891387685318015582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 54) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (12683/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right5 : conjugate Profile.A validA (12757/4800) ≤ (695613220325803083141713578676685832042005828882691753/5654062227402308787789717119473238580304491210937500000) := by
  let k : Knot := ⟨67840381934516997566316438818263992246723242115465216000000000000000, 209582101760879867516594692560767360053981576093343446687432048640000, 632611506191022883313123645425977718642471476994591103625670015582208⟩
  let c : Step := ⟨405193652153166096422518391494726897603317350238818504225672458282500, ⟨67881348348728662419919286909337823159915707841380352000000000000000, 209690981052445082617834801443640218288279344435570248157054894080000, 632541764130787071608701458240870075795498508256422379524140415582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 0) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (12757/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node5 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/16000) ≤ (4538509317352999187389089280544782495229598009069849168232807/16304433452675245411482440487320432203404312499399277343750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/16000))/(9/10) = (12683/4800) by norm_num,
    show ((477/200 : ℝ)+(111/16000))/(9/10) = (12757/4800) by norm_num]
  linarith only [left5,right5]

private theorem left6 : conjugate Profile.A validA (9503/3600) ≤ (3164004279730696866654977929326054657296619532302776951/24669881665124635003682048733113288028352392700195312500) := by
  let k : Knot := ⟨70421266029851883343295868555915339777848582848118784000000000000000, 216418293243602315061649594914810774622839700933780714185671311360000, 628284281521733508671976654591293757088243940499521600570207615582208⟩
  let c : Step := ⟨392876997027119362054282852429580325522352567755573565866822136589375, ⟨70462232444063548196898716646989170691041048574033920000000000000000, 216526427914324595997000131526710083477827717239024469511294156800000, 628216659408093947607740693667725627554485369034852957084921215582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 63) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (9503/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right6 : conjugate Profile.A validA (9577/3600) ≤ (3125752178051072342472974364735898810338491466084026951/25558452164384469196860619140293950199351412231445312500) := by
  let k : Knot := ⟨67471684206612013883890805998599514027991050582228992000000000000000, 208601647097422484789191256371995524672038799593457764724826439680000, 633240760739876257968772144962881771933227149162648958904774015582208⟩
  let c : Step := ⟨407027811130520865291538672872433144212903103890527119589162018729375, ⟨67512650620823678737493654089673344941183516308144128000000000000000, 208710634669311863417269847056024551186183027770671226034449285120000, 633170702983614111732439840716857360767052557970095531757612415582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 119) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (9577/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node6 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/4000) ≤ (3125683813801060340367470426037784098210596842142987196773087141/11227675187835865084808197926864669048455879706042815701904296875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/4000))/(9/10) = (9503/3600) by norm_num,
    show ((477/200 : ℝ)+(37/4000))/(9/10) = (9577/3600) by norm_num]
  linarith only [left6,right6]

private theorem left7 : conjugate Profile.A validA (1519/576) ≤ (6338263555441428699930397623833144505689065635359069527/49127738721452580992381049778486497719499871582031250000) := by
  let k : Knot := ⟨70789963757756867025721501375579817996580774381355008000000000000000, 217391086839427762521446072403107468978949017325560520692276920320000, 627676847035936190881029244379510061577046478722510265441529215582208⟩
  let c : Step := ⟨391188711839321885502856356112762398515932206584003248830444270488750, ⟨70830930171968531879324349466653648909773240107270144000000000000000, 217499116983341285642812616168540736788642489347083531057899765760000, 627609515510479926656861946098418515019914260568108391023455615582208⟩⟩
  have hm : InCell k c Cells.A.Block052.start Cells.A.Block052.steps := mem_of_lookup (i := 72) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift52 hm) (v := (1519/576)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right7 : conjugate Profile.A validA (7669/2880) ≤ (1559872594013274460480620570960347263972554172673849413/12830928813802748569433881379419495419920023864746093750) := by
  let k : Knot := ⟨67143952892918695055068021270008866722451324774907904000000000000000, 207729311800565619988729391621234688047064151175499755399843676160000, 633802496524175253904888963385315457463108831278221495976799615582208⟩
  let c : Step := ⟨408674581407652247311274229048756833993697756544454615999717850595625, ⟨67184919307130359908670869361082697635643790500823040000000000000000, 207838396034203673098453188472886766048243202026545300165466521600000, 633732155325289433921125103616591161284935848289138669444345215582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 111) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (7669/2880)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node7 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/3200) ≤ (12501139230387433928062642012073994121374574252422675599110603379/44898629661535957325654045333056848620424906084985306728515625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/3200))/(9/10) = (1519/576) by norm_num,
    show ((477/200 : ℝ)+(37/3200))/(9/10) = (7669/2880) by norm_num]
  linarith only [left7,right7]

end SpencerDiscrepancy.WallData.A
