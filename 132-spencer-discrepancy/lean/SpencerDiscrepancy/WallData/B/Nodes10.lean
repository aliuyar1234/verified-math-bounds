import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left80 : conjugate Profile.B validB (2669/1440) ≤ (14684252411006939273706101256884219871210001423137799/23001216310204763670193616044269036315018524560546875) := by
  let k : Knot := ⟨843252290687995547087265474881011576567839653112053760000000000000000, 2045046187496397135530396356446363042514312163987700662661021696000000, 1399670043698201645950008706157032986542075500426022295001569179992064⟩
  let c : Step := ⟨527601416600299022133478511259090208787012651343387882821408891068755, ⟨844028766093785598235596290235413981334476706199633920000000000000000, 2046485091314550476173970726949401451407675017954868536469880832000000, 1399127548095779272702172274081037869252490504881656446021212059992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 70) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (2669/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right80 : conjugate Profile.B validB (4963/1440) ≤ (34328552452553571666007526598765996150843040341652093/1956303728786586570649378422509135507701202568017578125) := by
  let k : Knot := ⟨35208306681292631757125408726184041137198875939962880000000000000000, 134597650707940735295297848500855111610609164322258251780456448000000, 2602694871679352503420797121712671276600653041664202204747601819992064⟩
  let c : Step := ⟨6410521977174902823417189633440031075937340301952208104253142592156515, ⟨35232571537723570855510746706009116286156283848949760000000000000000, 134681277677868782989009803123130011896723926076699254556983296000000, 2602488887586032442055520152554352572058605644637728708487485339992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 43) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (4963/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node80 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1147/1600) ≤ (31675395557629524279744398586602574273992139331240118780405210828/43459770359296262685191706353858860397699360826252478535830078125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/1600))/(9/10) = (2669/1440) by norm_num,
    show ((477/200 : ℝ)+(1147/1600))/(9/10) = (4963/1440) by norm_num]
  linarith only [left80,right80]

private theorem left81 : conjugate Profile.B validB (1109/600) ≤ (11507499719339600820183231072396392772426879598169677/17864090733527435816435558263785466594215577587890625) := by
  let k : Knot := ⟨848687618528525905125581182361828409934299024725114880000000000000000, 2055106805491330534239694459891330830143349375051054085883035648000000, 1395874937733868458911337722134543215359715774454453635618641819992064⟩
  let c : Step := ⟨526842177459322635317263543432207280976730980580501649990191969079655, ⟨849464093934315956273911997716230814700936077812695040000000000000000, 2056541807469049186804383651406411112526518410065595619851894784000000, 1395333222803904891181987386484264330195770494502641360179763099992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 77) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (1109/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right81 : conjugate Profile.B validB (2071/600) ≤ (423122203358436301510206009393298595328837063112603/24444373581365926227959207874144213533059201904296875) := by
  let k : Knot := ⟨34747274409104788887803987109507613307008125669212160000000000000000, 133007475545050140012530037094349381068575990369246474546446336000000, 2606633413153888511584337817883588621912789803483535356161628059992064⟩
  let c : Step := ⟨6488152392810711310342550423185180656796057409820193927357025148753525, ⟨34771539265535727986189325089332688455965533578199040000000000000000, 133091229028854990759381958754344807599015498367354871882973184000000, 2606424934625507508653150443184873868842410137791998588789135259992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 24) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (2071/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node81 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1443/2000) ≤ (1195637176588861253344166196327701889414672733894554160680123676/1626769025677825254938137043066138221854299319421163560986328125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1443/2000))/(9/10) = (1109/600) by norm_num,
    show ((477/200 : ℝ)+(1443/2000))/(9/10) = (2071/600) by norm_num]
  linarith only [left81,right81]

private theorem left82 : conjugate Profile.B validB (13271/7200) ≤ (52177897380656029375295370249230524190946857435083859/80278065978628657990648121830635455252093362207031250) := by
  let k : Knot := ⟨854122946369056263163896889842645243300758396338176000000000000000000, 2065140127211955772248197785600903633839663765174799281265049600000000, 1392085185095425144503993757288061540008045894218845868370892699992064⟩
  let c : Step := ⟨526119026067895735804815185392370034475717292830117401107497009233180, ⟨854899421774846314312227705197047648067395449425756160000000000000000, 2066571232834612982924986343625241252802912147370022113153908736000000, 1391544213731413811352000688297279377644205914025749305658644379992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 84) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (13271/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right82 : conjugate Profile.B validB (24889/7200) ≤ (34222664495685718795112654924592270951441177038527093/2004302170312833638507098154699779344638516392822265625) := by
  let k : Knot := ⟨34286242136916946018482565492831185476817375398461440000000000000000, 131414881255202494167324637208648102356024728815470342752436224000000, 2610619994938467532935209997115097507198303080242504203086796699992064⟩
  let c : Step := ⟨6567805869111765664481756567066506285287906245554288185810919862532375, ⟨34310506993347885116867903472656260625774783307448320000000000000000, 131498762795480009383176735584301177820175375719787733368963072000000, 2610408956969661228733255559565674554726188863203433251187660699992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 5) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (24889/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node82 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5809/8000) ≤ (8226994829815594921076802269950228238606709523788254946909586613/11100240909829797238277871919070588382046379741114829251220703125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5809/8000))/(9/10) = (13271/7200) by norm_num,
    show ((477/200 : ℝ)+(5809/8000))/(9/10) = (24889/7200) by norm_num]
  linarith only [left82,right82]

private theorem left83 : conjugate Profile.B validB (6617/3600) ≤ (52577407261073712898668973762346376720261338214771359/80173215494657750449672146841781744494439216308593750) := by
  let k : Knot := ⟨859558274209586621202212597323462076667217767951237120000000000000000, 2075146190255343819431527973559973236359648898725427077607063552000000, 1388300526344050263076761350248582955294887070662401513493043099992064⟩
  let c : Step := ⟨525431866582461608518649450123684186205823835768470479025205924356500, ⟨860334749615376672350543412677864481433854821038817280000000000000000, 2076573404741600721740856061595515541951531464994196210935922688000000, 1387760261538033813488203767443388089196399326791848528974387099992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 91) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (6617/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right83 : conjugate Profile.B validB (12463/3600) ≤ (34155589115991707151436092034823027804618843666339593/2027922638787249917251199991316013877852631027587890625) := by
  let k : Knot := ⟨33849474721160042247546481855979832795584033036697600000000000000000, 129903849306656041454554135681567334060598988038691168934952960000000, 2614442212972278232095462711982672587660772617539872483845805979992064⟩
  let c : Step := ⟨6645206699074059766063501511843418722160378537027492915109618129812975, ⟨33873739577590981345931819835804907944541440945684480000000000000000, 129987853623202287650961283965367116578251330036656165311479808000000, 2614228687945500865516700557118032530832746677353764906005370779992064⟩⟩
  have hm : InCell k c Cells.B.Block010.start Cells.B.Block010.steps := mem_of_lookup (i := 115) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift10 hm) (v := (12463/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node83 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2923/4000) ≤ (558858826360635238085641767456594987502789002649638121321893419/747759145080786250077153153959539963590708058043709857666015625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2923/4000))/(9/10) = (6617/3600) by norm_num,
    show ((477/200 : ℝ)+(2923/4000))/(9/10) = (12463/3600) by norm_num]
  linarith only [left83,right83]

private theorem left84 : conjugate Profile.B validB (329/180) ≤ (106785670879406849373174840413570777509896207762745843/159959892206670321724936322676212453321787338232421875) := by
  let k : Knot := ⟨870428929890647337278844012285095743400136511177359360000000000000000, 2095076681377802725215423963499912512625950740445100723411091456000000, 1380745455765366823725395423685483553814415091097958422271170459992064⟩
  let c : Step := ⟨524165235371410193032867838738721237965818996560238423223600127417885, ⟨871205405296437388427174827639498148166773564264939520000000000000000, 2096496128183446870075510599717001599128119270112884502499950592000000, 1380206493347555307414479905385935142336709467097730129984952219992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 105) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (329/180)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right84 : conjugate Profile.B validB (125/36) ≤ (8509245445635700068124215761748529447333929572659117/519245597042194910873943870150884370774697352783203125) := by
  let k : Knot := ⟨32975939889646234705674314582277127433117348313169920000000000000000, 126875087573146095258315454252555044794099205478442107699986432000000, 2622223892862810478806847573565913480706755150395027786683586459992064⟩
  let c : Step := ⟨6805968342052708839726197523916582032961437992865426092024773076414700, ⟨33000204746077173804059652562102202582074756222156800000000000000000, 126959341849097262677471503110441808439524290968224412236513280000000, 2622005202212798763092236380392546544770273942659618941136476059992064⟩⟩
  have hm : InCell k c Cells.B.Block010.start Cells.B.Block010.steps := mem_of_lookup (i := 79) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift10 hm) (v := (125/36)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node84 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/50) ≤ (6436949690205892909078179082452319868202993202362453101639212/8470097919079254523060268076803324607040679083328421826171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/50))/(9/10) = (329/180) by norm_num,
    show ((477/200 : ℝ)+(37/50))/(9/10) = (125/36) by norm_num]
  linarith only [left84,right84]

private theorem left85 : conjugate Profile.B validB (727/400) ≤ (6024773217814893578600412383006861842895976314670776/8866348263275595595530410895988082756654466650390625) := by
  let k : Knot := ⟨882076060977498104503806242601131814899692307491061760000000000000000, 2116310239213867960353022721123864398590177032163209222863978496000000, 1372669853262708353264008812523615266794940286449328191852451739992064⟩
  let c : Step := ⟨522967140596741905729150277117405075488683056332946907847717876230030, ⟨882852536383288155652137057955534219666329360578641920000000000000000, 2117721383076130987441241878366347157310406899976931474912837632000000, 1372132122761882069705938572550168184082689879377749144685189019992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (727/400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right85 : conjugate Profile.B validB (1393/400) ≤ (1884246914480355518333138882653358660970710583420776/118175424499257577532197688785654004651792960009765625) := by
  let k : Knot := ⟨32126669914563366262187485288399497219608071498629120000000000000000, 123921725190527418648208407496935249401404442824077054681546752000000, 2629972381881186818367853992643025194311359995698508223578838939992064⟩
  let c : Step := ⟨6970385327087381067391406156206720876179129037889508797901696786932190, ⟨32150934770994305360572823268224572368565479407616000000000000000000, 124006228357501155000776722852758903310532966877313843698073600000000, 2629748408153804902252801297606599273645136140401530905312040859992064⟩⟩
  have hm : InCell k c Cells.B.Block010.start Cells.B.Block010.steps := mem_of_lookup (i := 44) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift10 hm) (v := (1393/400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node85 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2997/4000) ≤ (1005409625974608473673429949500752670046311248822746664932699328/1301118250707464165839899073084092200690958422856460703408203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2997/4000))/(9/10) = (727/400) by norm_num,
    show ((477/200 : ℝ)+(2997/4000))/(9/10) = (1393/400) by norm_num]
  linarith only [left85,right85]

private theorem left86 : conjugate Profile.B validB (3253/1800) ≤ (55084945767919677601542969445495001379574231242115109/79649144854765533884076059668586133737685905859375000) := by
  let k : Knot := ⟨892946716658558820580437657562765481632611050717184000000000000000000, 2136015969554450249100180716951557376818680821272494081468006400000000, 1365148279465416863543673350001200347769765477135733913660364699992064⟩
  let c : Step := ⟨521997260488135992506787656099140707934778299683551419641295037587920, ⟨893723192064348871728768472917167886399248103804764160000000000000000, 2137419380021624832755776069208441415237354713007300012236865536000000, 1364611546224410665433575067134603253268558661256958382990366619992064⟩⟩
  have hm : InCell k c Cells.B.Block048.start Cells.B.Block048.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift48 hm) (v := (3253/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right86 : conjugate Profile.B validB (6287/1800) ≤ (16896651951104582882457319931315005202120292566880734/1089212885022493189649757604325104401944137489599609375) := by
  let k : Knot := ⟨31301664795911436917085993974346942155056202593075200000000000000000, 121044300962657865805616299111455028424304523251391680919633920000000, 2637681185065408784594104811973671013981550069137865773756651419992064⟩
  let c : Step := ⟨7138383508157680961741235410594852284160472957027488237348919276316770, ⟨31325929652342376015471331954172017304013610502062080000000000000000, 121129051743612759944008542865907655230095335312740188336160768000000, 2637451813188994637017026495211323136913570867904114143458170779992064⟩⟩
  have hm : InCell k c Cells.B.Block010.start Cells.B.Block010.steps := mem_of_lookup (i := 10) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift10 hm) (v := (6287/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node86 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1517/2000) ≤ (4702288023338871196528762339779769565324858132927703968663770027/5985028106164860251161274668779810993649464260559501684726562500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1517/2000))/(9/10) = (3253/1800) by norm_num,
    show ((477/200 : ℝ)+(1517/2000))/(9/10) = (6287/1800) by norm_num]
  linarith only [left86,right86]

private theorem left87 : conjugate Profile.B validB (134/75) ≤ (702184867414382056546909039551815301700687634329739/980399332589532347286760908170891116085580566406250) := by
  let k : Knot := ⟨915464503426470303882031302840435219865085590257008640000000000000000, 2176491048009934990138518093861827296156236557851713912484921344000000, 1349606890257333028406066782228148538217341504689467688164464539992064⟩
  let c : Step := ⟨520445349477051618866442128319411347246928444178306212447007402761900, ⟨916240978832260355030362118194837624631722643344588800000000000000000, 2177878479174932355411433065552313597644753674453022581173780480000000, 1349071752737779378902504753737676962392387673491624113570518939992064⟩⟩
  have hm : InCell k c Cells.B.Block048.start Cells.B.Block048.steps := mem_of_lookup (i := 35) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift48 hm) (v := (134/75)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right87 : conjugate Profile.B validB (527/150) ≤ (3729047784379665292963567064549167977549636192232177/253980302590505783144894489460318840773371031689453125) := by
  let k : Knot := ⟨29700184271469456423653687305891982323867280599941120000000000000000, 115434190827494169553631853477911683063109738510630595908861952000000, 2653192214643781169830983495789827730468253349365007674899896219992064⟩
  let c : Step := ⟨7490307659344166839327346259074435958871611451733721504553004964001155, ⟨29724449127900395522039025285717057472824688508928000000000000000000, 115519439830080923906112296236836442917414446397103987805388800000000, 2652951534674600522301493855298635418557151501943409508000143259992064⟩⟩
  have hm : InCell k c Cells.B.Block009.start Cells.B.Block009.steps := mem_of_lookup (i := 72) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift9 hm) (v := (527/150)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node87 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (777/1000) ≤ (1130002069001997911860064415480338563096985012601711824819649457/1391426815031455452880514613948360578233054866689802833642578125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/1000))/(9/10) = (134/75) by norm_num,
    show ((477/200 : ℝ)+(777/1000))/(9/10) = (527/150) by norm_num]
  linarith only [left87,right87]

end SpencerDiscrepancy.WallData.B
