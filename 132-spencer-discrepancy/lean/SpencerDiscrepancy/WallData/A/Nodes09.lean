import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left72 : conjugate Profile.A validA (451/240) ≤ (353442867427344625863109345879770119673960069600653407/575664842768632138535692201692304495569380310058593750) := by
  let k : Knot := ⟨260382528729341809499702466865269284251312153916604416000000000000000, 635434159316313368430948771543532011684308595454812206586805616640000, 447315387113473367278536695182434907833677707262117503229177215582208⟩
  let c : Step := ⟨165018162642165855192620767594860259467244642971830560374558666030625, ⟨260546394386188468914113859229564607904082016820264960000000000000000, 635742088473073116026211251418869888360858691976060863217296998400000, 447201775198994089795343627654501227369793563791259546816556415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (451/240)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right72 : conjugate Profile.A validA (821/240) ≤ (237641062433335632075304444718249886849909308444666189/13349650976939420606555350757901312331043809204101562500) := by
  let k : Knot := ⟨11593495221901153569606009773894148433467800433983488000000000000000, 43896306629327837341341401978596983877502369109905523999265259520000, 814221438169924914841898986314616562759958010220371611147513215582208⟩
  let c : Step := ⟨1913383198402241464935288222631910072816784371286053084588150611871875, ⟨11603736825454069783006721796662606161765916865462272000000000000000, 43931340871132213071117167944763727851468780713614805486670970880000, 814139105138812474890790430612034462397640259357863369170169215582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 36) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (821/240)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node72 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/160) ≤ (17290996579284079438808940265180741514962047625289615869587480031/24632038122074786605254109751787945867697006523090254943847656250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/160))/(9/10) = (451/240) by norm_num,
    show ((477/200 : ℝ)+(111/160))/(9/10) = (821/240) by norm_num]
  linarith only [left72,right72]

private theorem left73 : conjugate Profile.A validA (27023/14400) ≤ (3192840039714739868699618963749533673260628138209786913/5176543855526038977900112511115602644088858825683593750) := by
  let k : Knot := ⟨261201857013575106571759428686745902515161468434907136000000000000000, 636973023105409794569000544667560489544321864599721162443262525440000, 446747522956640408252898110284922700653629381207603990315871615582208⟩
  let c : Step := ⟨164876753974326930240740759303597798651058767828336569800627819005625, ⟨261365722670421765986170821051041226167931331338567680000000000000000, 637280561331846970368914658592329633135292036067042755521753907200000, 446634008399380602314999601603838860156218897032325389645458815582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 18) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (27023/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right73 : conjugate Profile.A validA (49297/14400) ≤ (4275063119955251943588770629427710763987111835588757027/241849970406322152632206535577663541573665358886718750000) := by
  let k : Knot := ⟨11511562393477823862400313591746486607082868982153216000000000000000, 43615904862589097290924533866782306669097679647441559204019568640000, 814882497134635176628105325450236354313525054357970538283871615582208⟩
  let c : Step := ⟨1925775149514757432568383045317758660545089910968009202898637277081250, ⟨11521803997030740075801025614514944335380985413632000000000000000000, 43650967538340876369896652159297264623006173353796592499425280000000, 814799630876881391347192632818298153414489831536202276750175615582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 28) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (49297/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node73 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11137/16000) ≤ (314318751366649134651560649512134625600322965244853679064463775723/445865795354558556129992098234523135675483364319227697998046875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11137/16000))/(9/10) = (27023/14400) by norm_num,
    show ((477/200 : ℝ)+(11137/16000))/(9/10) = (49297/14400) by norm_num]
  linarith only [left73,right73]

private theorem left74 : conjugate Profile.A validA (13493/7200) ≤ (1602116821739998732380567509668343409007986697962510644/2585660760171960917784798458669857325964798431396484375) := by
  let k : Knot := ⟨262185050954655063058227782872517844431780645856870400000000000000000, 638817080537805592903082592353984685077415276690951701650210816000000, 446066723133083274917156590545163903066933188156248408277855615582208⟩
  let c : Step := ⟨164710418732701530917376718039684826738017341491826827663152653528125, ⟨262348916611501722472639175236813168084550508760530944000000000000000, 639124150085736422172338031378211495118424089563312247176702197760000, 445953323094522161640893912632065490204866282395701844984671615582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 24) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (13493/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right74 : conjugate Profile.A validA (24667/7200) ≤ (533661684252187810732196657718436331495521035321885644/30403673361061700733477185160303460470323837493896484375) := by
  let k : Knot := ⟨11439871168607410368595329432367282508996053961801728000000000000000, 43370366088746331572228854917266277220201149183687146744179589120000, 815464448218078970024330507185434382876545583310470913383673215582208⟩
  let c : Step := ⟨1936759008548247764770879451433677514449408252251834036882114869688125, ⟨11450112772160326581996041455135740237294170393280512000000000000000, 43405453795730698232794806024161019479801383290748043719585300480000, 815381109323997922032603795181811765394142821637991176317382015582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 21) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (24667/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node74 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5587/8000) ≤ (79284381205420695864304229616682607546259627916870266534981114368/111989115475721213699336992284109137702301763891739602874755859375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5587/8000))/(9/10) = (13493/7200) by norm_num,
    show ((477/200 : ℝ)+(5587/8000))/(9/10) = (24667/7200) by norm_num]
  linarith only [left74,right74]

private theorem left75 : conjugate Profile.A validA (8983/4800) ≤ (84084791313511205192245338493456379754930382261022309/135086460108698088054950142244419485695845703125000000) := by
  let k : Knot := ⟨263004379238888360130284744693994462695629960375173120000000000000000, 640351647733537615349387911098455710453993048822890530146667724800000, 445499910663144513795148827850693978299203004637471160484703615582208⟩
  let c : Step := ⟨164574593760985561990426053374007603148488208194248982907909994835000, ⟨263168244895735019544696137058289786348399823278833664000000000000000, 640658327073889249212514899098115862821262213359293092441159106560000, 445386604137532664213398264827246787289089230282090690777132415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 29) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (8983/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right75 : conjugate Profile.A validA (16457/4800) ≤ (473741526216201282257186499106729292595167805280348003/27180626632289957865567659298705395791033829589843750000) := by
  let k : Knot := ⟨11368179943736996874790345272988078410909238941450240000000000000000, 43124651524351414341649330384935693223215537347470973772339609600000, 816049730769925585425220845855123388179565552581403366894022015582208⟩
  let c : Step := ⟨1947876929895262651418916023648773309259907411403392577907908211526250, ⟨11378421547289913088191057295756536139207355372929024000000000000000, 43159764405797604690789197673671675750199335376200310811745320960000, 815965913470805267823158236478029492192925980642170493289311615582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 14) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (16457/4800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node75 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11211/16000) ≤ (1045920711076198477964046381796489809389587463744436012762266341/1471099436242322378158427447950786702990795253454585351562500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11211/16000))/(9/10) = (8983/4800) by norm_num,
    show ((477/200 : ℝ)+(11211/16000))/(9/10) = (16457/4800) by norm_num]
  linarith only [left75,right75]

private theorem left76 : conjugate Profile.A validA (841/450) ≤ (6455620353145567654934480729111295906155100327334808201/10324089023294829182275315397595976932738705688476562500) := by
  let k : Knot := ⟨263987573179968316616753098879766404612249137797136384000000000000000, 642190553983282460529104401803728403242770617218389529385616015360000, 444820347523596719186824072144813812795596383557026839295634815582208⟩
  let c : Step := ⟨164414939137983351421917940258455604907085981472408110857435174506875, ⟨264151438836814976031164491244061728265019000700796928000000000000000, 642496765494978199178294404301814021572969196848554483744107397120000, 444707150917202756434198750940028440061193354092623374664543615582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 35) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (841/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right76 : conjugate Profile.A validA (772/225) ≤ (2130862214081613067748507444850325066514567065719964451/123121188201429463957232371272206546316106395629882812500) := by
  let k : Knot := ⟨11286247115313667167584649090840416584524307489619968000000000000000, 42843618329909615667918160548452461415701363473190499537093918720000, 816722756849824150572509268046493309705931214752949665035922815582208⟩
  let c : Step := ⟨1960750495182564907574257569639410902713589090228837334675565917374375, ⟨11296488718866583380985361113608874312822423921098752000000000000000, 42878760159803251673809913728186879330071255470446508448499630080000, 816638385600166265502093582897816512821589566631020884634054015582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (772/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node76 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (703/1000) ≤ (16161199773215805142885693345092725878960628617137508400236906616/22634596849168529664151703724802125081223935776972517073974609375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/1000))/(9/10) = (841/450) by norm_num,
    show ((477/200 : ℝ)+(703/1000))/(9/10) = (772/225) by norm_num]
  linarith only [left76,right76]

private theorem left77 : conjugate Profile.A validA (1075/576) ≤ (6479954591005128632424372229257035389488325790247308201/10315908785753028684053789621496691744898838500976562500) := by
  let k : Knot := ⟨264806901464201613688810060701243022876098452315439104000000000000000, 643720832390531356985795161253098509863852448252487390202072924160000, 444254544566129966799515171992634439658505431343082263416876415582208⟩
  let c : Step := ⟨164284665827230733836413292197519419607825050382357537232093777346875, ⟨264970767121048273103221453065538346528868315219099648000000000000000, 644026654388362569229884756746619918090873375077582905584564305920000, 444141437650470667316267291144051725439606233573800725057580415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 40) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (1075/576)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right77 : conjugate Profile.A validA (9889/2880) ≤ (4256427461328429689445036904890693442230862838074694527/247675774924037677882657577027273447470832342285156250000) := by
  let k : Knot := ⟨11214555890443253673779664931461212486437492469268480000000000000000, 42597523655870883754793594432408165423779377939242177317253939200000, 817315316665044395525883125459960288788417774911278488621100415582208⟩
  let c : Step := ⟨1972164196192325627637415842082236355623503216866934504164859811363750, ⟨11224797493996169887180376954229670214735608900747264000000000000000, 42632690973093733850832158008562081769406049840045398004659650560000, 817230454282924842856560162224613596222788474590705720732102015582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 127) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (9889/2880)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node77 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2257/3200) ≤ (326229596318395446465775799314725449688025030567315456668537401209/454966320520572644506812279801094304267528046932080371826171875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2257/3200))/(9/10) = (1075/576) by norm_num,
    show ((477/200 : ℝ)+(2257/3200))/(9/10) = (9889/2880) by norm_num]
  linarith only [left77,right77]

private theorem left78 : conjugate Profile.A validA (1491/800) ≤ (160603464521573177111342703084442011088682893036444917/254515713246900900613838223549077074880199218750000000) := by
  let k : Knot := ⟨265626229748434910760867022522719641139947766833741824000000000000000, 645249163842385093962034744594171940008046850434372687050529832960000, 443689186599661581031453090598799583199987173156599350929862015582208⟩
  let c : Step := ⟨164156906149642173186840351508300542309764381521568691385965789730000, ⟨265790095405281570175278414887014964792717629737402368000000000000000, 645554596632124009097076459067271565990166911656170332609021214720000, 443576167644147587291064581427297767033309433100664706568236415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (1491/800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right78 : conjugate Profile.A validA (2749/800) ≤ (52485002159447303877857110032624728045130947070819917/3075642270804581320238260034376690502013400390625000000) := by
  let k : Knot := ⟨11142864665572840179974680772082008388350677448916992000000000000000, 42351249976170017939067676393581443802245826093523431801413959680000, 817911338806609006467806833389271828333127704765576258549394815582208⟩
  let c : Step := ⟨1983720035032012857646613568750564465743431813081100578312810104815000, ⟨11153106269125756393375392794850466116648793880395776000000000000000, 42386442929574669594525356344628670528532187238763640392819671040000, 817825979175825666641792299097594752878107144758042258549190015582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (2749/800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node78 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5661/8000) ≤ (508147999618438191747619457710186120129060274589009888220620073/705673293936411794954070390033688747019922931411897265625000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5661/8000))/(9/10) = (1491/800) by norm_num,
    show ((477/200 : ℝ)+(5661/8000))/(9/10) = (2749/800) by norm_num]
  linarith only [left78,right78]

private theorem left79 : conjugate Profile.A validA (26801/14400) ≤ (6528093364950364476152599904733179922187816964894183201/10298467354174298903754840890197335008490570922851562500) := by
  let k : Knot := ⟨266609423689514867247335376708491583056566944255705088000000000000000, 647080593737265968876827341384200749001074689716646126225478123520000, 443011332256868693429418328166931032497290295552523928735788415582208⟩
  let c : Step := ⟨164006904573426571866544406623409574327670651665810642644130560156875, ⟨266773289346361526661746769072786906709336807159365632000000000000000, 647385559872535748519326131972503683814584591461484425095969505280000, 442898416574630658520452318473647392836156835022478836423929215582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (26801/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right79 : conjugate Profile.A validA (49519/14400) ≤ (4246299136164439401135113911247592318179873137024694527/250596463251798325656758501973211574444034256347656250000) := by
  let k : Knot := ⟨11071173440702426686169696612702804290263862428565504000000000000000, 42104796241420037870855146577598663632938396389411295181573980160000, 818510866551969916295368196960086607187364943979300960735276415582208⟩
  let c : Step := ⟨1995420717545748282638682419141177734692906378930930533031351768063750, ⟨11081415044255342899570408635471262018561978860044288000000000000000, 42140014981718805697681764503179046506966172880009352348979691520000, 818425003439887982124852505816067281064117657854989133916614015582208⟩⟩
  have hm : InCell k c Cells.A.Block031.start Cells.A.Block031.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift31 hm) (v := (49519/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node79 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11359/16000) ≤ (332325646686808522138804401712855505825805217225770521629108078921/459553162083077401989193609299120297613224728734499393701171875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11359/16000))/(9/10) = (26801/14400) by norm_num,
    show ((477/200 : ℝ)+(11359/16000))/(9/10) = (49519/14400) by norm_num]
  linarith only [left79,right79]

end SpencerDiscrepancy.WallData.A
