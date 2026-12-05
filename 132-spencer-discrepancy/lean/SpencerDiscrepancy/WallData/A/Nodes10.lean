import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left80 : conjugate Profile.A validA (6691/3600) ≤ (1638225131894047770174948645782116586930375847229307519/2572697742997476396455374663194498933407873382568359375) := by
  let k : Knot := ⟨267428751973748164319392338529968201320416258774007808000000000000000, 648604647185078155126074706522983955716462801960380834657935032320000, 442446922866443133076714348847195182836316678759460133802028415582208⟩
  let c : Step := ⟨163884655345741770603785664863875881411760264673717148730268390553125, ⟨267592617630594823733803730894263524973186121677668352000000000000000, 648909224764026483554212713987093320343572088027127672920426414080000, 442334091350508846203894287415533898107971629570278010785836415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 56) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (6691/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right80 : conjugate Profile.A validA (12389/3600) ≤ (1060367740139578943164234756525630672464250455028536913/63021110355788398799578097214383937390878278747558593750) := by
  let k : Knot := ⟨10999482215832013192364712453323600192177047408214016000000000000000, 41858161389074307588282498296726804636382242490698739233734000640000, 819113944005550040663136328144880095843491996748289297852870015582208⟩
  let c : Step := ⟨2007269019121316649073895255077515417561407405047798207878429582385625, ⟨11009723819384929405765424476092057920475163839692800000000000000000, 41893406068874753585128226896194572298060992993318728433139712000000, 819027571060109547981076110197304760757687226166687892587359615582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 106) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (12389/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node80 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2849/4000) ≤ (83867134937578032032675276446551315343469842297200384912930196891/115484322862808444565666927809843512116930138392472944549560546875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2849/4000))/(9/10) = (6691/3600) by norm_num,
    show ((477/200 : ℝ)+(2849/4000))/(9/10) = (12389/3600) by norm_num]
  linarith only [left80,right80]

private theorem left81 : conjugate Profile.A validA (8909/4800) ≤ (112425851329144166969971356237244947983164822920002731/175757029299100883821303900980826489947186035156250000) := by
  let k : Knot := ⟨268411945914828120805860692715740143237035436195971072000000000000000, 650430947736602428506947336551840834843011571059219788072883322880000, 441770181800052354112874693355139342694533599194619412300639615582208⟩
  let c : Step := ⟨163741251241617017239254500357164838103091258436508101850516683558750, ⟨268575811571674780220272085080035466889805299099631616000000000000000, 650735059425987952385501102844499439114860695736635932191374704640000, 441657449015158050567343793243161083870259741510891595396754815582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 62) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (8909/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right81 : conjugate Profile.A validA (16531/4800) ≤ (470755812633237923120834183237823782455572625393629253/28176812892824380776826644269284149300753357421875000000) := by
  let k : Knot := ⟨10927790990961599698559728293944396094090232387862528000000000000000, 41611344343174251022643303044482461516418071495263308917894021120000, 819720616120054231577698505886112597746950074230689327616044415582208⟩
  let c : Step := ⟨2019267787104876287802057838776571326848293157029709738823484591765000, ⟨10938032594514515911960440316712853822388348819341312000000000000000, 41646615117015619595384374292151785461531929605246488901299732480000, 819633726866673684702871709750796674459805161215520774112095615582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (16531/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node81 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11433/16000) ≤ (160783451847353423542187359096099459362406631149532144279912771/220461523800987301630462935288665461145226902625332226562500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11433/16000))/(9/10) = (8909/4800) by norm_num,
    show ((477/200 : ℝ)+(11433/16000))/(9/10) = (16531/4800) by norm_num]
  linarith only [left81,right81]

private theorem left82 : conjugate Profile.A validA (2669/1440) ≤ (13204090964385380750716346831506879443604661949949694527/20548908634905987853462445590822780600302725097656250000) := by
  let k : Knot := ⟨269231274199061417877917654537216761500884750714273792000000000000000, 651950730206401983383204275336458197769180973823315014137340231680000, 441206679339307437943776742978686125783698911887531203917458815582208⟩
  let c : Step := ⟨163624488075259693405783706051648509776050430925090288937507169103750, ⟨269395139855908077292329046901512085153654613617934336000000000000000, 652254453962569941714770425096986124591360632757971468015831613440000, 441094026943666402742681569058088429018397459721558903309151615582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 67) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (2669/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right82 : conjugate Profile.A validA (4963/1440) ≤ (1058073728052054313626969916024859246386292728589474413/63779363491109441447225469222904102544598547302246093750) := by
  let k : Knot := ⟨10856099766091186204754744134565191996003417367511040000000000000000, 41364344014090534035042426889491305532160879653234207434054041600000, 820330928718531811835690372583240532106609867711054547914796415582208⟩
  let c : Step := ⟨2031419942813217883200918589571308669079406995770348085552026146035625, ⟨10866341369644102418155456157333649724301533798989824000000000000000, 41399641038481134506980514561340400087938886447747641241459752960000, 820243516556925221382971029874494339602439334628642418305478015582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 92) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (4963/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node82 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1147/1600) ≤ (341849184883254723543676542538017766858172298190780925125035923911/466753047617246560397579357608523502883685737524382967431640625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/1600))/(9/10) = (2669/1440) by norm_num,
    show ((477/200 : ℝ)+(1147/1600))/(9/10) = (4963/1440) by norm_num]
  linarith only [left82,right82]

private theorem left83 : conjugate Profile.A validA (1109/600) ≤ (1478196691293253727639793740415214997076963124986598003/2279749632192835514142539120249254280575958496093750000) := by
  let k : Knot := ⟨271033796424374671436442970544465321681353242654539776000000000000000, 655287427859869132340762089280453827296810426467279782032745431040000, 439968364679389630237156525019606489319051153126200057820818815582208⟩
  let c : Step := ⟨163376355319572325381172801313593007422080557060163426868307154476250, ⟨271197662081221330850854362908760645334123105558200320000000000000000, 655590299118393456914666493270049911437620091420211514759236812800000, 439855883118503795839127330589998410307447364848047591133228415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 78) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (1109/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right83 : conjugate Profile.A validA (2071/600) ≤ (234653943316350459557189977306631188243554712657166189/14346057540887612844470984781383882496947574829101562500) := by
  let k : Knot := ⟨10712717316350359217144775815806783799829787326808064000000000000000, 40869789077900685330916836965413833876032744970405357426374082560000, 821562663148377725505067006351385572497962271434854711562284415582208⟩
  let c : Step := ⟨2056196488542151251503183218869949548078312123400115621026341281231875, ⟨10722958919903275430545487838575241528127903758286848000000000000000, 40905139080983732275716561679961751243082296612261555265779793920000, 821474184850039056244891326695525798031003460698528980065529215582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 78) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (2071/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node83 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1443/2000) ≤ (38714412701836985930546227131839134104644928382876254783333854309/52414380475399059488701682120629939050392456260478610205078125000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1443/2000))/(9/10) = (1109/600) by norm_num,
    show ((477/200 : ℝ)+(1443/2000))/(9/10) = (2071/600) by norm_num]
  linarith only [left83,right83]

private theorem left84 : conjugate Profile.A validA (13271/7200) ≤ (1675607425425618694881579911292388136143301259719151269/2561011351455513191609761955100149853481761566162109375) := by
  let k : Knot := ⟨272836318649687924994968286551713881861821734594805760000000000000000, 658614754408603488780148635926786189124754194373283450664150630400000, 438731887894951289069554941142949504311848907487567785260690815582208⟩
  let c : Step := ⟨163140214901735865388884449747894398865761208982163270218838322443125, ⟨273000184306534584409379678916009205514591597498466304000000000000000, 658916774431984804219635836108474494528938187368337038366642012160000, 438619568912320640513067067375324984160449421737004474804678015582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 89) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (13271/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right84 : conjugate Profile.A validA (24889/7200) ≤ (4215913988662584043890315357547501743769737038119225777/261422319920538285953665565931004698195925842773437500000) := by
  let k : Knot := ⟨10569334866609532229534807497048375603656157286105088000000000000000, 40374487579787798675009329722495367223191716821273502746694123520000, 822809532169209117467074209833509757936693198998652010133138815582208⟩
  let c : Step := ⟨2081623604855768987343607719354858581508330277123282804030846017522500, ⟨10579576470162448442935519519816833331954273717583872000000000000000, 40409891212203650910736454534844289599443363506842347754099834880000, 822719959740034399852672357414365076327061335231901581525855615582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (24889/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node84 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5809/8000) ≤ (71043688084560620435005881301947294553873812342293252867708856073/95374523136472692536454864767914093754571654096935486777343750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5809/8000))/(9/10) = (13271/7200) by norm_num,
    show ((477/200 : ℝ)+(5809/8000))/(9/10) = (24889/7200) by norm_num]
  linarith only [left84,right84]

private theorem left85 : conjugate Profile.A validA (6617/3600) ≤ (3376844956329933206261013128230844133003307659926193163/5114984143283392585033875622497626641699427673339843750) := by
  let k : Knot := ⟨274638840875001178553493602558962442042290226535071744000000000000000, 661932723427774430634362775571109940344077372372768251327555829760000, 437497158290175962530957380041369940613729384715320818851065215582208⟩
  let c : Step := ⟨162916031566976678123979713577844746584132134526229700612998477180625, ⟨274802706531847837967904994923257765695060089438732288000000000000000, 662233893416079346003861445575257446988221260000104557238047211520000, 437384993653572736242510597774065945536566463104481975734316415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 100) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (6617/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right85 : conjugate Profile.A validA (12463/3600) ≤ (2102485256641773516011069618320047151541193153327776951/132231776905201624709444048145763465945838517700195312500) := by
  let k : Knot := ⟨10436194020421621455325551201058425135780643676880896000000000000000, 39913888212153314509823277080660252980530327490098750866419875840000, 823981240431012373652812141550249372427260231032392730520006015582208⟩
  let c : Step := ⟨2105839992557303093699882601481565546465639204519821670424893257869375, ⟨10446435623974537668726263223826882864078760108359680000000000000000, 39949342240849422033285746692276828025717953691874634337825587200000, 823890625968750020360917686217095296680198385619591255324306815582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (12463/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node85 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2923/4000) ≤ (36189974900907814553947485233162139572573033591992770760144918981/48175734164404386002149173894608098253156723502077705119628906250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2923/4000))/(9/10) = (6617/3600) by norm_num,
    show ((477/200 : ℝ)+(2923/4000))/(9/10) = (12463/3600) by norm_num]
  linarith only [left85,right85]

private theorem left86 : conjugate Profile.A validA (329/180) ≤ (13716803358935677587849717335288191681182210649877819527/20408119449324197940889755356904733003013477050781250000) := by
  let k : Knot := ⟨278243885325627685670544234573459562403227210415603712000000000000000, 668540639750222357632883331916286990262682025337792396014366228480000, 435032579008177376411137318709485921217353153533886523746758015582208⟩
  let c : Step := ⟨162503428128639394426485346565463881265463851217452096822778471178750, ⟨278407750982474345084955626937754886055997073319264256000000000000000, 668840113019637198670076271829196515910991966401666402276857610240000, 434920698441314108876008983130378029483955090310398340789906815582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 122) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (329/180)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right86 : conjugate Profile.A validA (125/36) ≤ (1047195547655743734165861847442915654607904904072286913/67756624120509876292752239675164023528567790466308593750) := by
  let k : Knot := ⟨10159670724492883693506326586310066471731500026953728000000000000000, 38955143330878389006435920933052792747457047380793926578465669120000, 826458879865187322672691685589019237660019980773119335206956415582208⟩
  let c : Step := ⟨2158098638210611409674003608295819264274166806365597159265753888185625, ⟨10164791526269341800206682597694295335880558242693120000000000000000, 38972924127035592332065524966185110642733154265885885978168524800000, 826412448287218026857017278266374175525501567507483713527033215582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (125/36)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node86 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/50) ≤ (376230266450130871869806637510419083353950682842772780384630091231/492462275736478311394038644786225996849697567571921484033203125000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/50))/(9/10) = (329/180) by norm_num,
    show ((477/200 : ℝ)+(37/50))/(9/10) = (125/36) by norm_num]
  linarith only [left86,right86]

private theorem left87 : conjugate Profile.A validA (727/400) ≤ (172019307498181371005904682343939102550703728970819917/251410260685542966244104619803182767530173828125000000) := by
  let k : Knot := ⟨281685064119407533373183474223661359111394331392475136000000000000000, 674813414274117166010898567602529525455337132704523143974685245440000, 432685545198005132376601308608166282585483856178859801238777215582208⟩
  let c : Step := ⟨162153959148203126804035364780788675072142306054395111796046238835000, ⟨281848929776254192787594866587956682764164194296135680000000000000000, 675111271737534794778046401655295866697390081832028280861176627200000, 432573905233989956063088288523531588567550496768229742979526015582208⟩⟩
  have hm : InCell k c Cells.A.Block068.start Cells.A.Block068.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift68 hm) (v := (727/400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right87 : conjugate Profile.A validA (1393/400) ≤ (4291545175745139330070356422369930476814558992327441/285681146797481243134038358945983593569197570800781250) := by
  let k : Knot := ⟨9893389032117062145087813994330165535980472808505344000000000000000, 38029154107932850719178552017044527466891302286238918305917173760000, 828903283575198314876530882519855436667650341195533586403372415582208⟩
  let c : Step := ⟨2211094911443656134331880690280590428513621172263451322074569566260625, ⟨9898509833893520251788170005714394400129531024244736000000000000000, 38046987483267115373550375026489938839820877701045668105620029440000, 828855711780304206712091786815856978430426516625863350607097215582208⟩⟩
  have hm : InCell k c Cells.A.Block030.start Cells.A.Block030.steps := mem_of_lookup (i := 92) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift30 hm) (v := (1393/400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node87 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2997/4000) ≤ (1609723833460405378470446373596700167598590641963008771079797047/2071895361864457567395405165877392507677127410682628710937500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2997/4000))/(9/10) = (727/400) by norm_num,
    show ((477/200 : ℝ)+(2997/4000))/(9/10) = (1393/400) by norm_num]
  linarith only [left87,right87]

end SpencerDiscrepancy.WallData.A
