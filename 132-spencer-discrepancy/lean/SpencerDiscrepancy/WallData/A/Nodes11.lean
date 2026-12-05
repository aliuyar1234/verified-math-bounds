import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left88 : conjugate Profile.A validA (3253/1800) ≤ (14155021307393729177525156278264744502251040187260632027/20324086868272848964841187178179328072370333496093750000) := by
  let k : Knot := ⟨285290108570034040490234106238158479472331315273007104000000000000000, 681348535176423367355598810641742341366347192776467114069495644160000, 430231836693215236369475631238551402836234343182878413662662015582208⟩
  let c : Step := ⟨161834303149767607736249860143160032815564413509760422571242124186250, ⟨285453974226880699904645498602453803125101178176667648000000000000000, 681644703383248595892877546624535213110275174171618293067987025920000, 430120416806368388462179403026203249851960792652267844407340415582208⟩⟩
  have hm : InCell k c Cells.A.Block068.start Cells.A.Block068.steps := mem_of_lookup (i := 37) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift68 hm) (v := (3253/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right88 : conjugate Profile.A validA (6287/1800) ≤ (4154631847042107646364593674062726953813155658985632027/284555573877352021472535448552666853696389138183593750000) := by
  let k : Knot := ⟨9632228141517698703369657413734493464378503805796352000000000000000, 37118283629655011045940190267889088059249003816118045689071534080000, 831359802167720150401818801211428544273552802953150507808402815582208⟩
  let c : Step := ⟨2265826420851984082104064799191906580017465330357728245300868248206250, ⟨9637348943294156810070013425118722328527562021535744000000000000000, 37136169844416897971714014403150035712488820076253343328774389760000, 831311052822225956079032653037405625800059386267777775728274815582208⟩⟩
  have hm : InCell k c Cells.A.Block030.start Cells.A.Block030.steps := mem_of_lookup (i := 41) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift30 hm) (v := (6287/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node88 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1517/2000) ≤ (101705306612497473121221342877437822135690173953523804610051500599/128728994565976580458152792459646382997952166185341524780273437500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1517/2000))/(9/10) = (3253/1800) by norm_num,
    show ((477/200 : ℝ)+(1517/2000))/(9/10) = (6287/1800) by norm_num]
  linarith only [left88,right88]

private theorem left89 : conjugate Profile.A validA (134/75) ≤ (1624153530215640227365349233062565581019134201688160503/2251306283217995493179973502960195711590420410156250000) := by
  let k : Knot := ⟨292500197471287054724335370267152720194205283034071040000000000000000, 694307448616987624556770473676702181127999594571438531251116441600000, 425337190635545492395448772773163137823964056530171376884985215582208⟩
  let c : Step := ⟨161337986446529784805883839648815584581134436609013923804529317433750, ⟨292664063128133714138746762631448043846975145937731584000000000000000, 694600247069298918664642670856103466379297018316322828201607823360000, 425226112453453685096073401415922448585410710967951089340460415582208⟩⟩
  have hm : InCell k c Cells.A.Block068.start Cells.A.Block068.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift68 hm) (v := (134/75)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right89 : conjugate Profile.A validA (527/150) ≤ (457875689641865381672359729860805488000453001020973003/33203465722444086938711505905393214382219788574218750000) := by
  let k : Knot := ⟨9130389567424804246734768298080064777770798663335936000000000000000, 35360263315346656235684024341605776458158705804917710918191677440000, 836256228062918627539957647515769997680530984094487655354412415582208⟩
  let c : Step := ⟨2379498668234641266912067496506179865507573821145700761144754224311250, ⟨9135510369201262353435124309464293641919856879075328000000000000000, 35378254850597007009828874671260584908272587557346198189894533120000, 836205033054504378195677087236835791469707160361620962100063615582208⟩⟩
  have hm : InCell k c Cells.A.Block029.start Cells.A.Block029.steps := mem_of_lookup (i := 71) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift29 hm) (v := (527/150)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node89 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (777/1000) ≤ (1019414093974000650847642222187101279022211747830281177153153067/1247893439653577019422011108755386382293867830984299847412109375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/1000))/(9/10) = (134/75) by norm_num,
    show ((477/200 : ℝ)+(777/1000))/(9/10) = (527/150) by norm_num]
  linarith only [left89,right89]

private theorem left90 : conjugate Profile.A validA (3179/1800) ≤ (15107276876662437106064532244784453597048084145251257027/20223597862793882361688609715303300471815062011718750000) := by
  let k : Knot := ⟨299710286372540068958436634296146960916079250795134976000000000000000, 707118287076052088518321752562263224853296101422343511312737239040000, 420454737852474821541656404567301602775786521567983530335481215582208⟩
  let c : Step := ⟨161034140845733736989093293293454832472936662180392047694451040401250, ⟨299874152029386728372848026660442284568849113698795520000000000000000, 707407724123074377967389748329076348202471514252634892807228620800000, 420343868862388668803551199882527706235669199566235436349074815582208⟩⟩
  have hm : InCell k c Cells.A.Block068.start Cells.A.Block068.steps := mem_of_lookup (i := 125) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift68 hm) (v := (3179/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right90 : conjugate Profile.A validA (6361/1800) ≤ (70466050492158062565405075230707981720815396738996619/5411369880283407454900311700018587330556209594726562500) := by
  let k : Knot := ⟨8654155002214200323601659239346780411908384599572480000000000000000, 33682156986231366067194303029827996983942181737928269977826099200000, 841136299108869669612047188891837497150879177145400024240172415582208⟩
  let c : Step := ⟨2499163982203162911812256645917498141267107307702497350849421146839375, ⟨8659275803990658430302015250731009276057442815311872000000000000000, 33700253488707863071571331992563019265399011083858821889528954880000, 841082529496469591036420997124150345029516752039510252536671615582208⟩⟩
  have hm : InCell k c Cells.A.Block028.start Cells.A.Block028.steps := mem_of_lookup (i := 106) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift28 hm) (v := (6361/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node90 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1591/2000) ≤ (3291353078942818612109619097969978590574846554449599795342329761/3897479695708970074888162460921402784594034822526283017578125000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1591/2000))/(9/10) = (3179/1800) by norm_num,
    show ((477/200 : ℝ)+(1591/2000))/(9/10) = (6361/1800) by norm_num]
  linarith only [left90,right90]

private theorem left91 : conjugate Profile.A validA (1571/900) ≤ (7813440336196063405463006900051279765224327600900433201/10105042372066895241262119309849143508438231079101562500) := by
  let k : Knot := ⟨307084240930639742606949290689436525290723081459859456000000000000000, 720067411053676117923465633347681161119854778852954563684849418240000, 415467800307302471151811362670744622947781766379424162857823615582208⟩
  let c : Step := ⟨160926540137475106459535978293862367276339635314001301235416999016875, ⟨307248106587486402021360683053731848943492944363520000000000000000000, 720353414713096837915501628779335441258877104069562839387340800000000, 415357005398288782527582746454386500647083790960870848388345215582208⟩⟩
  have hm : InCell k c Cells.A.Block069.start Cells.A.Block069.steps := mem_of_lookup (i := 42) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift69 hm) (v := (1571/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right91 : conjugate Profile.A validA (3199/900) ≤ (506853859464820451231000585228508286600879113320713769/41227893604237520671365026156389684753568195159912109375) := by
  let k : Knot := ⟨8198403644109428827269974226150411502642203398766592000000000000000, 32066858114914080277875184217555676714085999076782189196271943680000, 846042736541631210318608190438954206727378714289464399184735615582208⟩
  let c : Step := ⟨2626277864297098359293390166240514576105834283220606843196677535323125, ⟨8203524445885886933970330237534640366791261614505984000000000000000, 32085060150166623927848768378865353712395901758745038067974799360000, 845986232069006059655140169677486399318036583458477445615660415582208⟩⟩
  have hm : InCell k c Cells.A.Block028.start Cells.A.Block028.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift28 hm) (v := (3199/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node91 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/500) ≤ (258994154610140815016280589487322561761197691528385775899609086329/296740962890870418521038567750442104738776627202602528039550781250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/500))/(9/10) = (1571/900) by norm_num,
    show ((477/200 : ℝ)+(407/500))/(9/10) = (3199/900) by norm_num]
  linarith only [left91,right91]

private theorem left92 : conjugate Profile.A validA (767/450) ≤ (5443350499451386573128964355563320077736346479927762759/6577706169232484174638667861797343617613824000000000000) := by
  rw [conjugate_tail validA (v := (767/450)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right92 : conjugate Profile.A validA (809/225) ≤ (997873874962593413847764090828528870803111767201974413/91119838996758767457648799255601878764331508239746093750) := by
  let k : Knot := ⟨7353471350993841221711232347752648918047597801766912000000000000000, 29046318855309234514094959855863061439191219956567571893300756480000, 855841551044311152850792027656295735378955192879977873779142015582208⟩
  let c : Step := ⟨2902234327718679732321509261541607655175830277268021701656643275395625, ⟨7358592152770299328411588359136877782196656017506304000000000000000, 29064731648575531951702616660319224433342330428093571101003612160000, 855779109357408292310368048127463102611869536949416714493177215582208⟩⟩
  have hm : InCell k c Cells.A.Block026.start Cells.A.Block026.steps := mem_of_lookup (i := 108) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift26 hm) (v := (809/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node92 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (851/1000) ≤ (2013536358876722851058863985078309912779798106930818621933889885674603/2161228397511830120854882520946620811884876675666254233600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/1000))/(9/10) = (767/450) by norm_num,
    show ((477/200 : ℝ)+(851/1000))/(9/10) = (809/225) by norm_num]
  linarith only [left92,right92]

private theorem left93 : conjugate Profile.A validA (499/300) ≤ (1892666553858612828046193642510923301615436069309254253/2139684079822040158503712687768497043800064000000000000) := by
  rw [conjugate_tail validA (v := (499/300)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right93 : conjugate Profile.A validA (1091/300) ≤ (218314037274598868211752799968077706067823969111072439/22397502505542246447848703413434556204746694458007812500) := by
  let k : Knot := ⟨6590471886301583323358186651502548159837923656597504000000000000000, 26287294872468529506993311491265262155075226854249920345575260160000, 865624820475476454389890409193396997433463228784962666106924415582208⟩
  let c : Step := ⟨3210196660145320308453157569033482144519981364991662339508382047079375, ⟨6595592688078041430058542662886777023986981872336896000000000000000, 26305918081888039960866210651336588075231040296242190785278115840000, 865555752966752247477209272429838575230498078093467920293113215582208⟩⟩
  have hm : InCell k c Cells.A.Block025.start Cells.A.Block025.steps := mem_of_lookup (i := 87) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift25 hm) (v := (1091/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node93 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/125) ≤ (85856649050442109316490825789801748172257921042321706216117223276487/86403732922651718902862327413744418367410649716332953600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/125))/(9/10) = (499/300) by norm_num,
    show ((477/200 : ℝ)+(111/125))/(9/10) = (1091/300) by norm_num]
  linarith only [left93,right93]

private theorem left94 : conjugate Profile.A validA (1423/900) ≤ (6147297985824742306157814071471669559066231663927762759/6101744379933393077256078466321786158972928000000000000) := by
  rw [conjugate_tail validA (v := (1423/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right94 : conjugate Profile.A validA (3347/900) ≤ (3811595723203108590828761288653470462114016394496569527/494790478699991369236730052745066374743259473144531250000) := by
  let k : Knot := ⟨5279546631528308008067047737139958937679020427313152000000000000000, 21467548712232639408098870734631686802922498069495582629644206080000, 885179402629563005859430154812084782430027312704308523071122815582208⟩
  let c : Step := ⟨3939860759528320706356751305502691013670881912068314741227328225428750, ⟨5284667433304766114767403748524187801828078643052544000000000000000, 21486592470384705011404104672487546512511983550019056141347061760000, 885094636368741911956573909823651796498315902974684430523641215582208⟩⟩
  have hm : InCell k c Cells.A.Block023.start Cells.A.Block023.steps := mem_of_lookup (i := 87) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift23 hm) (v := (3347/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node94 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/500) ≤ (1534950941807858862579689332783336885042463070077274387345687076064933/1360813499732270443500794183073547812404516146444448563200000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/500))/(9/10) = (1423/900) by norm_num,
    show ((477/200 : ℝ)+(481/500))/(9/10) = (3347/900) by norm_num]
  linarith only [left94,right94]

private theorem left95 : conjugate Profile.A validA (1349/900) ≤ (6616596310073646128177047215410569213286155119927762759/5784436520400665679001018869338081186545664000000000000) := by
  rw [conjugate_tail validA (v := (1349/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right95 : conjugate Profile.A validA (3421/900) ≤ (27211460659799527127265361652522312693017994998874707/4483364767969119532191569660787353525346198577880859375) := by
  let k : Knot := ⟨4214419862025021814392997369220355194674911553519616000000000000000, 17464064784577022734482280655386101349923434914858965859450224640000, 904715083932937077657869833721728137952442365561927581333138815582208⟩
  let c : Step := ⟨4855148553844665149093431435829508598653789595284411734900262403303125, ⟨4216980262913250867743175374912469626749440661389312000000000000000, 17473796994141069261605153093668999320902249881455275159301652480000, 904662854575891268661673001267780195300402904934988963935890815582208⟩⟩
  have hm : InCell k c Cells.A.Block020.start Cells.A.Block020.steps := mem_of_lookup (i := 86) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift20 hm) (v := (3421/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node95 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/250) ≤ (12577205642929722966856572484869115982089657605427074092131059043621/9843618663843017527699994692073608467295739960623104000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/250))/(9/10) = (1349/900) by norm_num,
    show ((477/200 : ℝ)+(259/250))/(9/10) = (3421/900) by norm_num]
  linarith only [left95,right95]

end SpencerDiscrepancy.WallData.A
