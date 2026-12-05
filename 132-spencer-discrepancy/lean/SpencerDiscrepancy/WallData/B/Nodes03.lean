import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left24 : conjugate Profile.B validB (9133/3600) ≤ (1569566781662239809258935671411712264752873965271477/9612480051874277372515844569633993916333630859375000) := by
  let k : Knot := ⟨272931105135202978638281597072445275472924160284426240000000000000000, 815716354964437339006733052558433172440285849642663232933986304000000, 1915912741518611011938860967885348577556566133721459367864637339992064⟩
  let c : Step := ⟨1070955632559753754648213195073953818410918112609841656173283158293200, ⟨273125223986650491425364300911045876664583423556321280000000000000000, 816208819318419736924293562655710416601323162770604736106201088000000, 1915637444342194745971278036993715674723502548354659306485258139992064⟩⟩
  have hm : InCell k c Cells.B.Block034.start Cells.B.Block034.steps := mem_of_lookup (i := 54) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift34 hm) (v := (9133/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right24 : conjugate Profile.B validB (9947/3600) ≤ (46650467729595554094025256643929483580255922682902093/478261309366783714449667258492148073384993521337890625) := by
  let k : Knot := ⟨172377540085391354929441008677333858193425785442795520000000000000000, 549948111245802674304278475507850069843210190845873154206728192000000, 2086724060514721106905849546167853034649126167866253894184540059992064⟩
  let c : Step := ⟨1567192552676809903348218558059286580196133853321771668469873163111535, ⟨172474599511115111322982360596634158789255417078743040000000000000000, 550216302335095491543959078690563756103078524352783820032835584000000, 2086522631215721433538154457705497944323941815119391069814855579992064⟩⟩
  have hm : InCell k c Cells.B.Block029.start Cells.B.Block029.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift29 hm) (v := (9947/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node24 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/4000) ≤ (8355814772991433115790136631100066837818095567869022493602823/28832368600748507556323621555403538273933859717722665820312500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/4000))/(9/10) = (9133/3600) by norm_num,
    show ((477/200 : ℝ)+(407/4000))/(9/10) = (9947/3600) by norm_num]
  linarith only [left24,right24]

private theorem left25 : conjugate Profile.B validB (379/150) ≤ (663382556382001715231458903299595213421789497956353/3971459041368265313941775705096466675934163330078125) := by
  let k : Knot := ⟨278366432975733336676597304553262108839383531897487360000000000000000, 829478745855248588557715532938371227472958323201974631196000256000000, 1908263216780593038656626878169821213570595902408886073891952539992064⟩
  let c : Step := ⟨1054125252849428387050539937437319464673585953870516847732093645857075, ⟨278560551827180849463680008391862710031042795169382400000000000000000, 829969244397597112763871211076195692896039652074904089568215040000000, 1907992245979491865556690463833588407706592187116118996937021339992064⟩⟩
  have hm : InCell k c Cells.B.Block034.start Cells.B.Block034.steps := mem_of_lookup (i := 82) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift34 hm) (v := (379/150)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right25 : conjugate Profile.B validB (208/75) ≤ (2576900678552921514718500481585190462280470079280151/27062649663379243762954420845960755032117468652343750) := by
  let k : Knot := ⟨168689281907888611974869635743922435551899783276789760000000000000000, 539737546892332302060009860925351183390319303790274736654647296000000, 2094450697578683980409332125288750402960026790862432199051253659992064⟩
  let c : Step := ⟨1596246401695049738268099187229509738127069273178027895313844311041620, ⟨168786341333612368368410987663222736147729414912737280000000000000000, 540006730836645129227967829538755065542520547648123022960754688000000, 2094245534024802231123278345901981336066119660933187779904870299992064⟩⟩
  have hm : InCell k c Cells.B.Block029.start Cells.B.Block029.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift29 hm) (v := (208/75)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node25 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/1000) ≤ (175009984918804118337440772218558799922802594863345825920044993/600589491149136411673989990817916964321199965103219493701171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/1000))/(9/10) = (379/150) by norm_num,
    show ((477/200 : ℝ)+(111/1000))/(9/10) = (208/75) by norm_num]
  linarith only [left25,right25]

private theorem left26 : conjugate Profile.B validB (9059/3600) ≤ (27045774316331313205194684203639834600527506376333859/158286086513547664892467545318578303257768333300781250) := by
  let k : Knot := ⟨283995879667711207501995715872679543397502166782443520000000000000000, 843675072431167428884644980568668250302673928923733895510228992000000, 1900465804632986888458235238163767527234010647034896478219212699992064⟩
  let c : Step := ⟨1037360836505156673721567135234859595863389771557540825146945401324860, ⟨284189998519158720289078419711280144589161430054338560000000000000000, 844163567144135059081154526303385896266529480777195495962443776000000, 1900199143250822906669522269719420513143871293834479035161712539992064⟩⟩
  have hm : InCell k c Cells.B.Block034.start Cells.B.Block034.steps := mem_of_lookup (i := 111) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift34 hm) (v := (9059/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right26 : conjugate Profile.B validB (10021/3600) ≤ (23057033171403745232939075255263715151519341908521359/248064255346850086569598538067050867399713216699218750) := by
  let k : Knot := ⟨165098083156109625413839614729811313506203412746731520000000000000000, 529759088719667722786668794169072322057629830757000263648673792000000, 2102113289729226340693740454871772145075465475473065346874152859992064⟩
  let c : Step := ⟨1625740765355344095766025928531733185897364748484710285435829016093380, ⟨165195142581833381807380966649111614102033044382679040000000000000000, 530029257283749355462484868536846716481703241830927725634781184000000, 2101904335301666441850028003809215714034160887393322807459256219992064⟩⟩
  have hm : InCell k c Cells.B.Block028.start Cells.B.Block028.steps := mem_of_lookup (i := 117) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift28 hm) (v := (10021/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node26 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/4000) ≤ (44112577986811580333461615987656668418395817176217452962418444/150489684792617453851056919820871101111201021511498440419921875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/4000))/(9/10) = (9059/3600) by norm_num,
    show ((477/200 : ℝ)+(481/4000))/(9/10) = (10021/3600) by norm_num]
  linarith only [left26,right26]

private theorem left27 : conjugate Profile.B validB (4511/1800) ≤ (54439002567380949308696086106700685735830738722902093/311485439774626045938995040466245616020488140869140625) := by
  let k : Knot := ⟨289819445211136591114476831030697579147280064939294720000000000000000, 858300254382827238435404594823170182201002411598367772756672512000000, 1892528519528982407709366996361852805109664426107231257393305499992064⟩
  let c : Step := ⟨1020692353576278099916220662355500728051198622814999519513668548729375, ⟨290013564062584103901559534869298180338939328211189760000000000000000, 858786709307852058119245078963414024485315875075082078488887296000000, 1892266142905351788386516888286237991027330728675964108306585499992064⟩⟩
  have hm : InCell k c Cells.B.Block035.start Cells.B.Block035.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift35 hm) (v := (4511/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right27 : conjugate Profile.B validB (5029/1800) ≤ (3275919999827195059519393423117548940470413150982962/36108282735237207884440660433907448093223333642578125) := by
  let k : Knot := ⟨161506884404330638852809593715700191460507042216673280000000000000000, 519743852195472730324941198464102304253011715190797401522700288000000, 2109919206206991324918351731695521264904716569216083030205470619992064⟩
  let c : Step := ⟨1656502061907323115093090434818904397109488741924159604461234567672810, ⟨161603943830054395246350945635000492056336673852620800000000000000000, 520015023790155080101321004360716422529435270377972382228807680000000, 2109706298068453025321910712911376198222128622193046039659222939992064⟩⟩
  have hm : InCell k c Cells.B.Block028.start Cells.B.Block028.steps := mem_of_lookup (i := 80) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift28 hm) (v := (5029/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node27 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/2000) ≤ (168658650028054838561909866095002485474906125608629105865178718/571730454255463777841155922825437761905921966555762706298828125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/2000))/(9/10) = (4511/1800) by norm_num,
    show ((477/200 : ℝ)+(259/2000))/(9/10) = (5029/1800) by norm_num]
  linarith only [left27,right27]

private theorem left28 : conjugate Profile.B validB (599/240) ≤ (870389332755321623139032501636430495431424944202811/4869142695137993026566641203859577644223096240234375) := by
  let k : Knot := ⟨295448891903114461939875242350115013705398699824250880000000000000000, 872380201697110032638230445265222254538992481617122426510901248000000, 1884975735245311279402156551556558279632988229537410467269908379992064⟩
  let c : Step := ⟨1005194635815691781984766654203949119760740044055595918325770215937015, ⟨295643010754561974726957946188715614897057963096145920000000000000000, 872864715634330032646724078551025163351441408191183026003116032000000, 1884717342426247977281057117483183846782807818805095411424368539992064⟩⟩
  have hm : InCell k c Cells.B.Block035.start Cells.B.Block035.steps := mem_of_lookup (i := 42) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift35 hm) (v := (599/240)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right28 : conjugate Profile.B validB (673/240) ≤ (93842200678683527190644858360759411456550789047413/1059763792780319063380767111024366249422995800781250) := by
  let k : Knot := ⟨158012745078275408685320924620889370010640303322562560000000000000000, 509963334918355392675041910684722894152626973957147721702834176000000, 2117657639127619081535436351465846261255389552597022758419240859992064⟩
  let c : Step := ⟨1687728007851260297118585574916214932318261856902724289325574336901620, ⟨158109804503999165078862276540189670606469934958510080000000000000000, 510235500866223329610359312023896255070052297870044609608941568000000, 2117440717557297083269340658104165882384118332662299027994777499992064⟩⟩
  have hm : InCell k c Cells.B.Block028.start Cells.B.Block028.steps := mem_of_lookup (i := 44) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift28 hm) (v := (673/240)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node28 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/800) ≤ (59949230008202121729216405648712573462025692033320433546652783/201844511752250090073065991023915847740217047478623470283203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/800))/(9/10) = (599/240) by norm_num,
    show ((477/200 : ℝ)+(111/800))/(9/10) = (673/240) by norm_num]
  linarith only [left28,right28]

private theorem left29 : conjugate Profile.B validB (2237/900) ≤ (55191933503188729350349893813675926959233865583995843/301893025313554590521481430201878088829188746826171875) := by
  let k : Knot := ⟨301466576297987358339439061346733650646835861252997120000000000000000, 887369409812702568760057871599991237747865479911405362769559552000000, 1877027422570212126105329543356511748173986075961093987934607259992064⟩
  let c : Step := ⟨989259410515330160340322777746914418136785523008378677396910335834925, ⟨301660695149434871126521765185334251838495124524892160000000000000000, 887851881103033609632452765585279211243056986273087952661774336000000, 1876773126020310097414232231366071822989854626117643806037186459992064⟩⟩
  have hm : InCell k c Cells.B.Block035.start Cells.B.Block035.steps := mem_of_lookup (i := 73) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift35 hm) (v := (2237/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right29 : conjugate Profile.B validB (2533/900) ≤ (45371043757205835572129865342794407879625302259152093/524990552446378094888496788472533942360269018212890625) := by
  let k : Knot := ⟨154518605752220178517832255526078548560773564428451840000000000000000, 500146672386823651582705741961036791955015910307259449882968064000000, 2125543763751820473566749029555718316469652508648673531012781979992064⟩
  let c : Step := ⟨1720317466426420675348084951914484876863619579509110535933875996676015, ⟨154615665177943934911373607445378849156603196064399360000000000000000, 500419851659244776963468737968585323353648172538845085309075456000000, 2125322653499141376842895920498105593842672187199098766192220059992064⟩⟩
  have hm : InCell k c Cells.B.Block028.start Cells.B.Block028.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift28 hm) (v := (2533/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node29 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/250) ≤ (7598085423705427903809709509632596030678886824168105465959556/25398245594753082388813020679800670272461599696469036279296875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/250))/(9/10) = (2237/900) by norm_num,
    show ((477/200 : ℝ)+(37/250))/(9/10) = (2533/900) by norm_num]
  linarith only [left29,right29]

private theorem left30 : conjugate Profile.B validB (493/200) ≤ (6218342088261890726804928861449382067620162501607177/32524531944359799258231288757997370441881505908203125) := by
  let k : Knot := ⟨313501945087733151138566699339970924529710184110489600000000000000000, 917160283460587975810042495447319804356009886479600639446876160000000, 1861499775052596728816860128460595631502499984633235521629788059992064⟩
  let c : Step := ⟨959203325039778561046528480068146774571582229383232054147608730102995, ⟨313696063939180663925649403178571525721369447382384640000000000000000, 917638764245714603070430668249136533645901609812884084379090944000000, 1861253204644855947530964750018453321253412970328843732642109339992064⟩⟩
  have hm : InCell k c Cells.B.Block036.start Cells.B.Block036.steps := mem_of_lookup (i := 7) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift36 hm) (v := (493/200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right30 : conjugate Profile.B validB (567/200) ≤ (4987004634314695205279267337915598397676955548794677/60591152948441975630014726942514948523279834228515625) := by
  let k : Knot := ⟨147821505377280987363478973094357807448528981548072960000000000000000, 481227797193500681879590094128516532501872182448203414441558016000000, 2141095838984072985490301925329177745205409800059156910880266139992064⟩
  let c : Step := ⟨1786935334705654372087521806871443393873746315199254729825698099750975, ⟨147918564803004743757020325013658108044358613184020480000000000000000, 481502974804451742083169835964739502669696771488950614027665408000000, 2140866166420090520880638528657352333988765210147971570592061339992064⟩⟩
  have hm : InCell k c Cells.B.Block027.start Cells.B.Block027.steps := mem_of_lookup (i := 67) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift27 hm) (v := (567/200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node30 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/2000) ≤ (106236584228538729246746419706114994839671593199173595777121516/349596473853149208118337316102353156815061205612883356005859375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/2000))/(9/10) = (493/200) by norm_num,
    show ((477/200 : ℝ)+(333/2000))/(9/10) = (567/200) by norm_num]
  linarith only [left30,right30]

private theorem left31 : conjugate Profile.B validB (22/9) ≤ (56760685286239605824311952685799956911801964646027093/283957226550845340757601975386812143869032177978515625) := by
  let k : Knot := ⟨325925551580373969511859745010409400795903033511772160000000000000000, 947656563942181791696652055668772156962519407967784865508622336000000, 1845954837158498752271323821056874948738253519091582728441108379992064⟩
  let c : Step := ⟨930486414045170581021604205274275777869070103721628031512773038256775, ⟨326119670431821482298942448849010001987562296783667200000000000000000, 948131049733237711284274485152781982436527352359162513320837120000000, 1845715648648076459298050377684536578878650970653488943081133979992064⟩⟩
  have hm : InCell k c Cells.B.Block036.start Cells.B.Block036.steps := mem_of_lookup (i := 71) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift36 hm) (v := (22/9)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right31 : conjugate Profile.B validB (257/90) ≤ (44395583475428500936846552029574382330178415134933343/566503748608251575483324469497203463685697999365234375) := by
  let k : Knot := ⟨141415583279513065389749746420537968123773293575536640000000000000000, 462999973664980846010760786036265391228927979193873345118470144000000, 2156548911208328364913084099598278346238581024092710846452930459992064⟩
  let c : Step := ⟨1856350155227523489524256488539823554555410758162296935407253675768585, ⟨141512642705236821783291098339838268719602925211484160000000000000000, 463277136866626706495197196318566432337253148976129828544577536000000, 2156310316844268413797650177611864417844040159094178051244103579992064⟩⟩
  have hm : InCell k c Cells.B.Block027.start Cells.B.Block027.steps := mem_of_lookup (i := 1) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift27 hm) (v := (257/90)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node31 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/200) ≤ (6862230090127707156170408808980353869355159302648073399526083604/22195146498443301055895767882210136892689325134281123862841796875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/200))/(9/10) = (22/9) by norm_num,
    show ((477/200 : ℝ)+(37/200))/(9/10) = (257/90) by norm_num]
  linarith only [left31,right31]

end SpencerDiscrepancy.WallData.B
