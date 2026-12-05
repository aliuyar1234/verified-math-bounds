import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left0 : conjugate Profile.B validB (53/20) ≤ (5530995828454921333820209442765323736932883881450927/43669044360535864189852995631321514595023029833984375) := by
  let k : Knot := ⟨217801351324109347106793706909874537041693391066234880000000000000000, 672819605498915853464310007612301804683884762032589458424987648000000, 2001463175664436989774167138772358301643174468042350824589301659992064⟩
  let c : Step := ⟨1287873800108581062064183483273743235938365741024147650810072123302945, ⟨217995470175556859893876410748475138233352654338129920000000000000000, 673334054066715950763739830875147426727710398040013063357202432000000, 2001132118046388935894963146837545926080011452546052456337315739992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (53/20)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right0 : conjugate Profile.B validB (53/20) ≤ (5530995828454921333820209442765323736932883881450927/43669044360535864189852995631321514595023029833984375) := by
  let k : Knot := ⟨217801351324109347106793706909874537041693391066234880000000000000000, 672819605498915853464310007612301804683884762032589458424987648000000, 2001463175664436989774167138772358301643174468042350824589301659992064⟩
  let c : Step := ⟨1287873800108581062064183483273743235938365741024147650810072123302945, ⟨217995470175556859893876410748475138233352654338129920000000000000000, 673334054066715950763739830875147426727710398040013063357202432000000, 2001132118046388935894963146837545926080011452546052456337315739992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (53/20)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node0 : wallDual (conjugate Profile.B validB) (477/200) (9/10) 0 ≤ (22123983313819685335280837771061294947731535525803708/78604279848964555541735392136378726271041453701171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-0)/(9/10) = (53/20) by norm_num,
    show ((477/200 : ℝ)+0)/(9/10) = (53/20) by norm_num]
  linarith only [left0,right0]

private theorem left1 : conjugate Profile.B validB (38123/14400) ≤ (49850358112953708300578335774856401708299834624464593/391287836330911468858329990625968382362024723486328125) := by
  let k : Knot := ⟨218966064432794423829289929941478144191648970697605120000000000000000, 675905022118232877699562307084801432069096974321014546578276352000000, 1999480487934423528603688981158081701088869364582761963899525019992064⟩
  let c : Step := ⟨1282193167293278519238946315941931055827168973715943714399327663603635, ⟨219160183284241936616372633780078745383308233969500160000000000000000, 676418961208967866229753116147556253204545887832398993750491136000000, 1999150890565639557210520656902236500693157951550816797185218459992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 32) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (38123/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right1 : conjugate Profile.B validB (38197/14400) ≤ (49671876056513240382636782813389677928093160434308343/394479851792514357951896813874096082667938189599609375) := by
  let k : Knot := ⟨216830757066871783171380187716871531083397074706759680000000000000000, 670246084413661121353723543399257752623531042561187115043913728000000, 2003122145029754745578894243733108360563718068269620624573798299992064⟩
  let c : Step := ⟨1292652936380760367968175274012473090151721850347312155068275060079665, ⟨217024875918319295958462891555472132275056337978654720000000000000000, 670760959274077922999367964939167064590564843779989530856128512000000, 2002789858898889316780274916577883488408187184835405469675100059992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 21) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (38197/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node1 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/16000) ≤ (1198884208232680724081411622656796623665310580453145155123689924/4259449481981242648254629241645519573770273970852593697544921875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/16000))/(9/10) = (38123/14400) by norm_num,
    show ((477/200 : ℝ)+(37/16000))/(9/10) = (38197/14400) by norm_num]
  linarith only [left1,right1]

private theorem left2 : conjugate Profile.B validB (19043/7200) ≤ (24961487361116764386050364245389641866419571190161984/194786048694888079383971621217612077846689048681640625) := by
  let k : Knot := ⟨220130777541479500551786152973081751341604550328975360000000000000000, 678987387487917827731359958124575210851185350518271440171565056000000, 1997506524052247499763031860824387247510979206993136207134136219992064⟩
  let c : Step := ⟨1276570941036998372447832499322327118891432747497691503750965958147070, ⟨220324896392927013338868856811682352533263813600870400000000000000000, 679500819342188503406375982104770030344786276100955860463779840000000, 1997178371918883624972125253839452727637168228841694087300454299992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 38) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (19043/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right2 : conjugate Profile.B validB (19117/7200) ≤ (49602779132416556724463500150878403039748511413214593/396246821464461732227853976738630457180258347705078125) := by
  let k : Knot := ⟨215666043958186706448883964685267923933441495075389440000000000000000, 667155038607095305501543641679775161997077859741302463370625024000000, 2005121063608037957844001372121926894179633561332293846595737499992064⟩
  let c : Step := ⟨1298443038269512560122460184067300120963833026013463472484695524353155, ⟨215860162809634219235966668523868525125100758347284480000000000000000, 667670427113221699092501721965760197071351159986902570062839808000000, 2004787289088062210761313176083923191526241386765198439192401819992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (19117/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node2 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/8000) ≤ (199838134269728964033010487150761080304509288321747945935454398/709961310748653185426370902281701286283574330371747435443359375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/8000))/(9/10) = (19043/7200) by norm_num,
    show ((477/200 : ℝ)+(37/8000))/(9/10) = (19117/7200) by norm_num]
  linarith only [left2,right2]

private theorem left3 : conjugate Profile.B validB (12683/4800) ≤ (617244487862090974715150057128910000248040860612603/4788566777069564467189724999182223773920964404296875) := by
  let k : Knot := ⟨221295490650164577274282376004685358491560129960345600000000000000000, 682066714993957072362904135214209559553071139214998751684853760000000, 1995541194513074404023337504260498890784649708527372275238246299992064⟩
  let c : Step := ⟨1271006225189660595745571373372919000435701517336795787912266462150005, ⟨221489609501612090061365079843285959683219393232240640000000000000000, 682579641829385950346915343768427452753861108258149450377068544000000, 1995214472831648738226347006501787899510554354754682358516357019992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 44) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (12683/4800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right3 : conjugate Profile.B validB (12757/4800) ≤ (2751940453146599635308377977391158910245336919905151/22112912321234930633589556654930607344486390136718750) := by
  let k : Knot := ⟨214501330849501629726387741653664316783485915444019200000000000000000, 664060902861154859804924096349823688198819722051757426417336320000000, 2007128967327558119638645454993884736783031783534133052329891739992064⟩
  let c : Step := ⟨1304294190067191662182922349000618668748990878892520935867215871435300, ⟨214695449700949142513470445492264917975145178715914240000000000000000, 664576807320671734658463588825236163626829955997451403189551104000000, 2006793688725135153024720072365681117183687660491468865897174939992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (12757/4800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node3 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/16000) ≤ (166565745442287498757903118956114899530981937785037215725366607/591709875285471850395616962848264641722456886742799850634765625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/16000))/(9/10) = (12683/4800) by norm_num,
    show ((477/200 : ℝ)+(111/16000))/(9/10) = (12757/4800) by norm_num]
  linarith only [left3,right3]

private theorem left4 : conjugate Profile.B validB (9503/3600) ≤ (50071835958525611587338840873833008529625621452433343/386193003172575539690017613580715344483767522021484375) := by
  let k : Knot := ⟨222460203758849653996778599036288965641515709591715840000000000000000, 685143017885349875332094486302275705566915248630616989278142464000000, 1993584411182275326846149039517733791433971280154861947180226459992064⟩
  let c : Step := ⟨1265498142154308987604210766171630992470994370006421309704943621834105, ⟨222654322610297166783861302874889566833174972863610880000000000000000, 685655441896932798678222887776662992200525844704344676130357248000000, 1993259105394898861101726535683850177017151430644061848191047579992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 50) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (9503/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right4 : conjugate Profile.B validB (9577/3600) ≤ (7066904685214726796000259447148509092869541538294049/57119564169311199969001983120679954450645113134765625) := by
  let k : Knot := ⟨213336617740816553003891518622060709633530335812648960000000000000000, 660963663244554143077383893065635799896747653850880897624047616000000, 2009145951219697236673752964894181433914844787430433774228674459992064⟩
  let c : Step := ⟨1310207363162352195427736896806258258210474345671774600691610987511745, ⟨213530736592264065790974222460661310825189599084544000000000000000000, 661480085989538823915693475142359794266628999049637980956262400000000, 2008809152591787436925721165717112162030409366494115505000355739992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 3) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (9577/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node4 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/4000) ≤ (57124665385058937279442754889571365715890038470075189498684228/202908541619966119194942159885371924769305729056752902689453125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/4000))/(9/10) = (9503/3600) by norm_num,
    show ((477/200 : ℝ)+(37/4000))/(9/10) = (9577/3600) by norm_num]
  linarith only [left4,right4]

private theorem left5 : conjugate Profile.B validB (1519/576) ≤ (25074031862900454873667551495901164283548314448677609/192264558864435366220359724890058797085732330664062500) := by
  let k : Knot := ⟨223624916867534730719274822067892572791471289223086080000000000000000, 688216309276199862487715628529263976517765058695450817271431168000000, 1991636087267196235217376773458393422026992713175387110484940699992064⟩
  let c : Step := ⟨1260045832245874172373347921746280207976101983815708454834325388561720, ⟨223819035718982243506357525906493173983130552494981120000000000000000, 688728232636650375048939502483132857425738909886096141243645952000000, 1991312183036968454421834023500879900356878564125075834965268379992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 56) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (1519/576)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right5 : conjugate Profile.B validB (7669/2880) ≤ (24701501487455749204045458809830175306169927873208859/200830353259076944929819355492286558549177295410156250) := by
  let k : Knot := ⟨212171904632131476281395295590457102483574756181278720000000000000000, 657863305678270474641724295057833133110985901774108663230758912000000, 2011172111832888709552175839232199353309687415630299399857837979992064⟩
  let c : Step := ⟨1316183549933373100003519917844151934565108547869454953593212396057100, ⟨212366023483578989068477999429057703675234019453173760000000000000000, 658380249065585997540634343761236479053028251191720679042973696000000, 2010833776981354158942482349583316104382511276624055730474260379992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 125) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (7669/2880)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node5 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/3200) ≤ (375019605157508656397840699134408797701091142817446272052411003/1331897791904226276838062890453999322127671369473137213769531250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/3200))/(9/10) = (1519/576) by norm_num,
    show ((477/200 : ℝ)+(37/3200))/(9/10) = (7669/2880) by norm_num]
  linarith only [left5,right5]

private theorem left6 : conjugate Profile.B validB (6323/2400) ≤ (2790304372657172210361731961572336105531155681311401/21271221976859584909933419650450326575957895898437500) := by
  let k : Knot := ⟨224789629976219807441771045099496179941426868854456320000000000000000, 691286602147763653682190701081592290457367664328094795664719872000000, 1989696137289850349244186068931121444546919700549606009024747419992064⟩
  let c : Step := ⟨1254648453220933134684298847149877724022537732411931409236084129202120, ⟨224983748827667320228853748938096781133086132126351360000000000000000, 691798027007850368927994545539924828045219176284975644756934656000000, 1989373620496375726140158794125906687260485404998124995718092699992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 62) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (6323/2400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right6 : conjugate Profile.B validB (6397/2400) ≤ (101442831481648775432701143425508604979119320141163/829620199265101456941650132978144420241553320312500) := by
  let k : Knot := ⟨211201310374893912345981776397454096525278439821803520000000000000000, 655277282344871909776265575659116241409914403447436820969684992000000, 2012867659731529438848207105098217667378582431455528523613542299992064⟩
  let c : Step := ⟨1321212571817973497372537474310080150898250046275862916808094319324360, ⟨211395429226341425133064480236054697716937703093698560000000000000000, 655794661419334388666166834946278875514059059374460943021899776000000, 2012528032132206955154917068690988301776282606056233617896970139992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (6397/2400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node6 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/8000) ≤ (3471324129188767378835318197214962108025389432247537114446949/12326480576789622835071040269657907566663755485494015849609375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/8000))/(9/10) = (6323/2400) by norm_num,
    show ((477/200 : ℝ)+(111/8000))/(9/10) = (6397/2400) by norm_num]
  linarith only [left6,right6]

private theorem left7 : conjugate Profile.B validB (37901/14400) ≤ (25152036504192862730667087924249395482749762833833859/190625692482892170524521878708106686465603974707031250) := by
  let k : Knot := ⟨225954343084904884164267268131099787091382448485826560000000000000000, 694353909350457847209752117120249435721169532477423819818008576000000, 1987764477060170952000802211187330701748854153164004360574146459992064⟩
  let c : Step := ⟨1249305180063963553270175288403947283194970004690570048779296130843420, ⟨226148461936352396951349971969700388283041711757721600000000000000000, 694864837839334948538973694178015858757246839967313728750223360000000, 1987443333795130386112278590916085161011540559056313118196438939992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 68) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (37901/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right7 : conjugate Profile.B validB (38419/14400) ≤ (49238264413443923770254371876743472988101322013214593/405055237525239354139906942550410325354604219580078125) := by
  let k : Knot := ⟨210036597266208835623485553365850489375322860190433280000000000000000, 652171171471343185622494147555964671202433257650128973136396288000000, 2014910900257893813778699916270877632114695460777316387719157659992064⟩
  let c : Step := ⟨1327306932924939694238353599341572187722619215351624336270311428932035, ⟨210230716117656348410568257204451090566982123462328320000000000000000, 652689075574751874622943789450976471479497955961948988948611072000000, 2014569706057347338397087123592922721206199791880976497748940699992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 114) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (38419/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node7 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/16000) ≤ (38472084166286763713196078005743677145350380196466398990172127/136585119207756873442366350950710222579102629537579260537109375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/16000))/(9/10) = (37901/14400) by norm_num,
    show ((477/200 : ℝ)+(259/16000))/(9/10) = (38419/14400) by norm_num]
  linarith only [left7,right7]

end SpencerDiscrepancy.WallData.B
