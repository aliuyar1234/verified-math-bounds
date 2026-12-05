import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left72 : conjugate Profile.B validB (27023/14400) ≤ (49727361372356103075790912698101469854386699852193234/81125179767302713325067549286019061591710130615234375) := by
  let k : Knot := ⟨817628602296923859192348568185732219268816901221908480000000000000000, 1997248653311122737142658610869439176599967815895322393688670208000000, 1417641235104523096276534222950006393882733962481307654233200539992064⟩
  let c : Step := ⟨531670762722644335513255727105957025275037494322342799947277325567250, ⟨818405077702713910340679383540134624035453954309488640000000000000000, 1998706033496169751422571400908538497256175661085284425577529344000000, 1417094555278354069771139811071342234139433244591437851597936539992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 37) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (27023/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right72 : conjugate Profile.B validB (49297/14400) ≤ (34612084630919345097318487769078767883906454096183343/1855082167725294194358621335572170304200847504248046875) := by
  let k : Knot := ⟨37319349190784333316649812970965579096493364021821440000000000000000, 141848873173584934448612548478370722881140523056554176858292224000000, 2585241263573869285138197953082161144823890487095916609808045979992064⟩
  let c : Step := ⟨6078833685526120256049817728887792989865084367926340981980626378848885, ⟨37343614047215272415035150950790654245450771930808320000000000000000, 141931939492137370360114086223585012748471720496478003314819072000000, 2585045937350885433754773364513169485995608940897679040645109659992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 2) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (49297/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node72 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11137/16000) ≤ (14572715399898811463025178297102138163152042802089095741395210782/20764483130565873384805197820077844093487968532600307043212890625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11137/16000))/(9/10) = (27023/14400) by norm_num,
    show ((477/200 : ℝ)+(11137/16000))/(9/10) = (49297/14400) by norm_num]
  linarith only [left72,right72]

private theorem left73 : conjugate Profile.B validB (13493/7200) ≤ (99806426095960573000643164430776919347609355940089593/162086589734497794903389379353421588581165571533203125) := by
  let k : Knot := ⟨820734503920084063785671829603341838335365113572229120000000000000000, 2003074802374625816264760153145160337117085675267077081244106752000000, 1415455347374648213937361716920449343097311885203605332064409499992064⟩
  let c : Step := ⟨531134112974786066036217785766382394757609472445317043524341022681275, ⟨821510979325874114934002644957744243102002166659809280000000000000000, 2004529935248029656713427883534107673274972251788504492972965888000000, 1414909219347847221997641276624922320363837205120504743649023899992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 41) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (13493/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right73 : conjugate Profile.B validB (24667/7200) ≤ (34582330378477028650382877622895538890599728986339593/1866148341874934931007386917825261524028306013720703125) := by
  let k : Knot := ⟨37076700626474942332796433172714827606919284931952640000000000000000, 141017864075254509719232180987186506670336698831306824293023744000000, 2587200922168182879559659138353813535981277758591540645209773979992064⟩
  let c : Step := ⟨6115095924127238611705916737522084223981204920305913490787735790504155, ⟨37100965482905881431181771152539902755876692840939520000000000000000, 141100993343204110296974482741263088515274154131128240509550592000000, 2587004430760153784971896974263696483882272182254031728200325019992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (24667/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node73 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5587/8000) ≤ (29413168277389902252789204294871328662993734076914824612884773652/41734532248532230704247398716553327885295045842253834536767578125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5587/8000))/(9/10) = (13493/7200) by norm_num,
    show ((477/200 : ℝ)+(5587/8000))/(9/10) = (24667/7200) by norm_num]
  linarith only [left73,right73]

private theorem left74 : conjugate Profile.B validB (8983/4800) ≤ (794928643048517357931498432192398207357408588156093/1285130912572136129078736783259804136674212011718750) := by
  let k : Knot := ⟨823840405543244268378995091020951457401913325922549760000000000000000, 2008891965573516084646420461603614272374522218481655878879543296000000, 1413271648256135118424403077814906559869466420764493081597122459992064⟩
  let c : Step := ⟨530609505828756906366293617096514775946931861189967904966461646171260, ⟨824616880949034319527325906375353862168550379010129920000000000000000, 2010344853379306540712165464426684217375234836874763433968402432000000, 1412726059646137731802392909797913836280398467233912931089848219992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (8983/4800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right74 : conjugate Profile.B validB (16457/4800) ≤ (60941631067382792213436835452059609475700092498229/3311033121244997416000705922117597023007483447265625) := by
  let k : Knot := ⟨36834052062165551348943053374464076117345205842083840000000000000000, 140186223414597013637985542578007292498501945537470415727755264000000, 2589172314183615159394446137964122227337526452972742518143129499992064⟩
  let c : Step := ⟨6151821063338772712402232757822802323503043170468774159985423170894385, ⟨36858316918596490447328391354289151266302613751070720000000000000000, 140269416008725297552480580065151365061129164153533362824282112000000, 2588974642716531673315997704662558100381198924815356564167137179992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 110) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (16457/4800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node74 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11211/16000) ≤ (10708928894771423940438616453380022857586606600768899525250999/15131207107798569051589436141597339349864359944351530380859375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11211/16000))/(9/10) = (8983/4800) by norm_num,
    show ((477/200 : ℝ)+(11211/16000))/(9/10) = (16457/4800) by norm_num]
  linarith only [left74,right74]

private theorem left75 : conjugate Profile.B validB (841/450) ≤ (100542579398153539270705670107356894479354548640245843/161808828882316758615337288047805028174480921044921875) := by
  let k : Knot := ⟨826169831760614421823987537084158671701824485185290240000000000000000, 2013248946360459306648780409370342765294852631783991131666120704000000, 1411635280426881897565268954270062382088794663676512628401182619992064⟩
  let c : Step := ⟨530223931175761540594782099608086106138483112357415049610490162234365, ⟨826946307166404472972318352438561076468461538272870400000000000000000, 2014700151807589151374807421985226230028864782544862552354979840000000, 1411090088276308375575705932399322717918574548786111436045096859992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 48) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (841/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right75 : conjugate Profile.B validB (772/225) ≤ (17263411698218419295964263363284120081099074178990109/944353619093236492336475765923566296260295188916015625) := by
  let k : Knot := ⟨36591403497856160365089673576213324627771126752215040000000000000000, 139353947397332411841544935032815432288804096695616629882486784000000, 2591155589950567072719640153201805452728920330640760588242196379992064⟩
  let c : Step := ⟨6189018136950307119641439126179686714994943975154562201526169474278990, ⟨36615668354287099463475011556038399776728534661201920000000000000000, 139437203699246678782123352699452215250457715522289343379013632000000, 2590956723260144627257815866282869048401059384017081262779340699992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 100) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (772/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node75 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (703/1000) ≤ (14984322417185376464277162864280271311775140638018833922454134436/21083328029807565139751071391757813130180703794434256920615234375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/1000))/(9/10) = (841/450) by norm_num,
    show ((477/200 : ℝ)+(703/1000))/(9/10) = (772/225) by norm_num]
  linarith only [left75,right75]

private theorem left76 : conjugate Profile.B validB (1075/576) ≤ (50451261858861933178280527670639745775867648879380734/80827569362511480176497185602003261143063473779296875) := by
  let k : Knot := ⟨829275733383774626417310798501768290768372697535610880000000000000000, 2019050405589169064347472912942829596992656136845092932181557248000000, 1409455292424431400442297768997433580740346607414444581573826459992064⟩
  let c : Step := ⟨529720310947210189318867169870873340191869882819474770570857338771530, ⟨830052208789564677565641613856170695535009750623191040000000000000000, 2020499369773472096569545422654596870524256241173773233510416384000000, 1408910618111283411824142109872501380458569394236764391362467739992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 52) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (1075/576)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right76 : conjugate Profile.B validB (9889/2880) ≤ (2464364431749092921340421557792821464974650980904837/135728967619338500668849862777007411562983823095703125) := by
  let k : Knot := ⟨36348754933546769381236293777962573138197047662346240000000000000000, 138521032180405172190905781236311328715711105488934049157218304000000, 2593150902744041193218025599445858217938222517533548143039682459992064⟩
  let c : Step := ⟨6226696416735851119652504163691434663511907203228874831976003108660090, ⟨36373019789977708479621631757787648287154455571333120000000000000000, 138604352576632996500107638937806601841014187038871930013745152000000, 2592950825368072840747028123236472387410959990340745696624711579992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (9889/2880)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node76 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2257/3200) ≤ (7562320782115044405087582711738375997836839195794775537247906742/10595767178957264368614981089151432658175578496668761521689453125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2257/3200))/(9/10) = (1075/576) by norm_num,
    show ((477/200 : ℝ)+(2257/3200))/(9/10) = (9889/2880) by norm_num]
  linarith only [left76,right76]

private theorem left77 : conjugate Profile.B validB (1491/800) ≤ (5627150758573081032305302082014374095088811225920776/8974570224437406573576990537256564582284762744140625) := by
  let k : Knot := ⟨831605159601144779862303244564975505068283856798351360000000000000000, 2023395618318131527219743801844334871212496387541386195848134656000000, 1407821651334247687335829473060321824253431284380222829483202459992064⟩
  let c : Step := ⟨529350437067622336265056945529904351959189211692235021097743438498990, ⟨832381635006934831010634059919377909834920909885931520000000000000000, 2024842902939188974632449590527859397419886605710125356696993792000000, 1407277357336517387076783117560781721236263388630645347822540699992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 55) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (1491/800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right77 : conjugate Profile.B validB (2749/800) ≤ (3828403220292233222975624563127855073434858996294677/212297997787588486395621747516958314297305701025390625) := by
  let k : Knot := ⟨36130371225668317495768251959536896797580376481464320000000000000000, 137770858753111878749297698329578621517631987540797124008476672000000, 2594957105031966376194614061991020936771318577983126899402413979992064⟩
  let c : Step := ⟨6261026160976188102987234689056579777764367539235909688268523170564615, ⟨36154636082099256594153589939361971946537784390451200000000000000000, 137854237168847705945048170188548921313964227186185280705003520000000, 2594755924566223675621600599838727154509950649423344527426918299992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (2749/800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node77 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5661/8000) ≤ (1695707904535466280580325283109259559383521163241596192371016554/2365943505038353257307226408774530754068349024042625504580078125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5661/8000))/(9/10) = (1491/800) by norm_num,
    show ((477/200 : ℝ)+(5661/8000))/(9/10) = (2749/800) by norm_num]
  linarith only [left77,right77]

private theorem left78 : conjugate Profile.B validB (26801/14400) ≤ (101654092678378646297131643314103856873334550612902093/161394947270177651925520857256271040877077762744140625) := by
  let k : Knot := ⟨834711061224304984455626505982585124134832069148672000000000000000000, 2029181399744929634143467435888481856984127543730787352523571200000000, 1405645223714058685650897549252935048355747627918703046494197659992064⟩
  let c : Step := ⟨528867701500622092907976546009013198411462208850095635520024222268255, ⟨835487536630095035603957321336987528901469122236252160000000000000000, 2030626446753011880635931063853278440219791801135310725852430336000000, 1405101426079518457907891981447834056591731866551064266480752539992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 59) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (26801/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right78 : conjugate Profile.B validB (49519/14400) ≤ (34432545064439849706077170578571642020180442988995843/1922467369646345370333169850025456009882459393896484375) := by
  let k : Knot := ⟨35887722661358926511914872161286145308006297391595520000000000000000, 136936718290292377660161912489288324985207734132237571763208192000000, 2596975721338238658124872732749526157081553475711615442568550299992064⟩
  let c : Step := ⟨6299645163567519613505043146822635296712513240758178468915488802931385, ⟨35911987517789865610300210141111220456963705300582400000000000000000, 137020161548648964321485653953774049675191016078480000459735040000000, 2596773299959468590282549736585026260317650692155413299340973979992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 71) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (49519/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node78 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11359/16000) ≤ (30812085504875639350010169491306393948867555525795623455584206396/42810590055429122246502032785491803826985641409858952111044921875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11359/16000))/(9/10) = (26801/14400) by norm_num,
    show ((477/200 : ℝ)+(11359/16000))/(9/10) = (49519/14400) by norm_num]
  linarith only [left78,right78]

private theorem left79 : conjugate Profile.B validB (6691/3600) ≤ (51022482390593944978589694534623626072337157995552609/80643420924954273348708341353657338832259979492187500) := by
  let k : Knot := ⟨837040487441675137900618952045792338434743228411412480000000000000000, 2033514863635735338139780641566049642447962201854959036670148608000000, 1404014196583604007882953322201654473515762701749448787932682139992064⟩
  let c : Step := ⟨528513455806413517870008645166534894133365456888582735088775705829800, ⟨837816962847465189048949767400194743201380281498992640000000000000000, 2034958233760062297660566676880487190103370841276622572559007744000000, 1403470763195112480199134723841112502936491838458334416569046939992064⟩⟩
  have hm : InCell k c Cells.B.Block047.start Cells.B.Block047.steps := mem_of_lookup (i := 62) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift47 hm) (v := (6691/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right79 : conjugate Profile.B validB (12389/3600) ≤ (34389501773403877533593417816189776474228306012589593/1933207074602395534853323768968092901407949376025390625) := by
  let k : Knot := ⟨35669338953480474626446830342860468967389626210713600000000000000000, 136185435700488827967986673085618997039011617699056545494466560000000, 2598803157887349739373796360171741377414806260821967355924387739992064⟩
  let c : Step := ⟨6334837610239303442743891042917886960499408025103989437670253286125455, ⟨35693603809911413724832168322685544116347034119700480000000000000000, 136268937660211316227844504214130255068142059132407848430993408000000, 2598599605698289150282492943009766073851082240242253793417697179992064⟩⟩
  have hm : InCell k c Cells.B.Block011.start Cells.B.Block011.steps := mem_of_lookup (i := 62) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift11 hm) (v := (12389/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node79 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2849/4000) ≤ (2591138677160710394780908646595558699568543880065523096797069711/3585076027673008488183169445724151500050277174742420700097656250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2849/4000))/(9/10) = (6691/3600) by norm_num,
    show ((477/200 : ℝ)+(2849/4000))/(9/10) = (12389/3600) by norm_num]
  linarith only [left79,right79]

end SpencerDiscrepancy.WallData.B
