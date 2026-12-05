import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left48 : conjugate Profile.A validA (476/225) ≤ (4758462435291335485103954541494948187582852898750433201/12075952686707302994582574222596450053262762329101562500) := by
  let k : Knot := ⟨184184998295645181798405017467943785713325903714451456000000000000000, 483440214836541973173934283195854708238606586802667121216313098240000, 503645449267264986475957143464235153929604382504616831461830015582208⟩
  let c : Step := ⟨192314016426846532804252286896234772357712499021539998324176527816875, ⟨184348863952491841212816409832239109366095766618112000000000000000000, 483786919716926115226877118970446835578867975945313466166804480000000, 503513044668658273470292660303754196082417554422383687320415615582208⟩⟩
  have hm : InCell k c Cells.A.Block063.start Cells.A.Block063.steps := mem_of_lookup (i := 60) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift63 hm) (v := (476/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right48 : conjugate Profile.A validA (1433/450) ≤ (4741157582300285850862148212520092017251326408821569527/141472082233180145870243667251625584255293129394531250000) := by
  let k : Knot := ⟨20851904833737410483849678356579934814965054490804224000000000000000, 74378178932341671357966949193638711240241838773572419974028328960000, 757943638303717140967998843616897328541599877208676751092166015582208⟩
  let c : Step := ⟨1126497637593445262554720407869736883308030289994172892647311586308750, ⟨20872388040843242910651102402116850271561287353761792000000000000000, 74443403510725901474470221171484528333144200790019918628839751680000, 757846691737946604428380250732388676590115321107747401240620415582208⟩⟩
  have hm : InCell k c Cells.A.Block039.start Cells.A.Block039.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift39 hm) (v := (1433/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node48 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/1000) ≤ (144521477796953279194696438628801320536868264146738766093072426657/304214824249009634849015016967736882095729087498386030615234375000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/1000))/(9/10) = (476/225) by norm_num,
    show ((477/200 : ℝ)+(481/1000))/(9/10) = (1433/450) by norm_num]
  linarith only [left48,right48]

private theorem left49 : conjugate Profile.A validA (419/200) ≤ (119985678305622219822075321336854482051246415800507417/292485613628305642428907331600316762428012695312500000) := by
  let k : Knot := ⟨190411893255818239546037927311166084518580694053552128000000000000000, 496551327433012739614905076047839078247965129304680257238985605120000, 498661512566864808120473432975391854603290465073759467107986815582208⟩
  let c : Step := ⟨188646637231097973517131430281791857518188071623975645726146972887500, ⟨190575758912664898960449319675461408171350556957212672000000000000000, 496894601835499739710731831481671522802357592549147386829476986880000, 498531632890150808040115175776624719499051455150109592680082815582208⟩⟩
  have hm : InCell k c Cells.A.Block063.start Cells.A.Block063.steps := mem_of_lookup (i := 98) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift63 hm) (v := (419/200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right49 : conjugate Profile.A validA (641/200) ≤ (14498331537456075991070076237088085986626709096513573/456555428764069608875842186297396290008114685058593750) := by
  let k : Knot := ⟨19837986081998705357179188102502619713451527774404608000000000000000, 71138978947403439697796315666955719703596400932966147408862904320000, 762851658652005822604784351651767167443948671916780846190636415582208⟩
  let c : Step := ⟨1177871899783705838014190597614817055826480795867772419960904643395625, ⟨19848227685551621570579900125271077441749644205883392000000000000000, 71171803424443886131831148160522569693069065465865759264268615680000, 762800974730535026126065170092456585841077809844559660480146815582208⟩⟩
  have hm : InCell k c Cells.A.Block038.start Cells.A.Block038.steps := mem_of_lookup (i := 73) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift38 hm) (v := (641/200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node49 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (999/2000) ≤ (630584922558970775659207179106993732633588734355639898792984147/1284044293907902814897877539035311582642468394475567871093750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(999/2000))/(9/10) = (419/200) by norm_num,
    show ((477/200 : ℝ)+(999/2000))/(9/10) = (641/200) by norm_num]
  linarith only [left49,right49]

private theorem left50 : conjugate Profile.A validA (1867/900) ≤ (4967785723924011677495684823764241678065279890016839451/11635690900773017956777634367602344702415549926757812500) := by
  let k : Knot := ⟨196638788215991297293670837154388383323835484392652800000000000000000, 509533267927725979915067505950545207009020331615796642669658112000000, 493769359976078709461052696296121073502560500096711656869932415582208⟩
  let c : Step := ⟨185302684523776194084461834497001843669374076521519464567833087784375, ⟨196802653872837956708082229518683706976605347296313344000000000000000, 509873174967303229781797679546866160332343583662102351972149493760000, 493641782548177349560477061915053667283567758544063053565996415582208⟩⟩
  have hm : InCell k c Cells.A.Block064.start Cells.A.Block064.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift64 hm) (v := (1867/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right50 : conjugate Profile.A validA (2903/900) ≤ (4653075355146790480098254286702933950374270120917663277/154668510824011052180171236176106194302642818359375000000) := by
  let k : Knot := ⟨18875275348024581297512257962267593253428583215398912000000000000000, 68043594990597402576380255983208425185872066870631424296726036480000, 767723976947355707017842524697394934493160484667336409511570815582208⟩
  let c : Step := ⟨1231576642564470401970766895634640124533468893896695708027855852945000, ⟨18885516951577497510912969985036050981726699646877696000000000000000, 68076629074161852282935818414011058190828144150697715192131747840000, 767670982106534334781576849772887233714726998145625940693036415582208⟩⟩
  have hm : InCell k c Cells.A.Block037.start Cells.A.Block037.steps := mem_of_lookup (i := 107) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift37 hm) (v := (2903/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node50 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/500) ≤ (162735594462195614458832277535249602101833506753996011942028424819/320466254587748785572271517827960600409694981593176579101562500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/500))/(9/10) = (1867/900) by norm_num,
    show ((477/200 : ℝ)+(259/500))/(9/10) = (2903/900) by norm_num]
  linarith only [left50,right50]

private theorem left51 : conjugate Profile.A validA (3697/1800) ≤ (1270963378747836309549925907240591728620565885125791894/2861224991679533303896810393250902259155459075927734375) := by
  let k : Knot := ⟨202865683176164355041303746997610682129090274731753472000000000000000, 522388328990678322082576740644896385038190933447531048964330618880000, 488960766694895370525416582019073301628407608211176459053510015582208⟩
  let c : Step := ⟨182264268278048994091533163778311494131556981937220563005393889918125, ⟨203029548833011014455715139361906005781860137635414016000000000000000, 522724926123952435845949662794385282192007626572904299770822000640000, 488835281159675003302190860354300638825013326582088150998265215582208⟩⟩
  have hm : InCell k c Cells.A.Block064.start Cells.A.Block064.steps := mem_of_lookup (i := 46) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift64 hm) (v := (3697/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right51 : conjugate Profile.A validA (5843/1800) ≤ (159038935336100222749608705588755706685634822334633863/5581467248885871045049942042984206426843288574218750000) := by
  let k : Knot := ⟨17943289424709205878047463890337939978299987950829568000000000000000, 65027802538357109048530990645991371602186446984984324974806302720000, 772658066028306803136671893544201407468517944136589340604050815582208⟩
  let c : Step := ⟨1288860512666674369681154304514726833138740869977864008800191953856250, ⟨17953531028262122091448175913106397706598104382308352000000000000000, 65061048883133842161314292240267898055204862822890811454212014080000, 772602606258001726804898144822753961691561302342306953459346815582208⟩⟩
  have hm : InCell k c Cells.A.Block037.start Cells.A.Block037.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift37 hm) (v := (5843/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node51 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1073/2000) ≤ (5974321789142575760296308817530978948214542384691207672117228787/11374926695244216086248999131482141373238999106565935302734375000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1073/2000))/(9/10) = (3697/1800) by norm_num,
    show ((477/200 : ℝ)+(1073/2000))/(9/10) = (5843/1800) by norm_num]
  linarith only [left51,right51]

private theorem left52 : conjugate Profile.A validA (61/30) ≤ (289113385185145764434952671890743071334050660768622157/625768795465839451821830997968358282787442321777343750) := by
  let k : Knot := ⟨209420309450030731617759441569423628239884790878175232000000000000000, 535785187338438257121898447077726010090736099403895420551985889280000, 483980783002338865636623327700277100982667182210613934166060415582208⟩
  let c : Step := ⟨179380794508719137870217094161901940993447953144612053830984649115625, ⟨209584175106877391032170833933718951892654653781835776000000000000000, 536118356529598977726784509470563629358116978441831875454477271040000, 483857282684806291497042792949718913250376473310962985078828415582208⟩⟩
  have hm : InCell k c Cells.A.Block064.start Cells.A.Block064.steps := mem_of_lookup (i := 86) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift64 hm) (v := (61/30)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right52 : conjugate Profile.A validA (49/15) ≤ (507736673226749469784137616705882579435298556057691753/18817542511205125451155865363959407954579506835937500000) := by
  let k : Knot := ⟨17062511519158411525586229932250575344661974843654144000000000000000, 62159553950332782062997077858690821134882195619102313921915125760000, 777537531741603246045310301582693814843783144495110632221126015582208⟩
  let c : Step := ⟨1348543483959101170158516544620176055111431028653914151182409517762500, ⟨17072753122711327738986941955019033072960091275132928000000000000000, 62193010203652873489962202911888967936256591455807869585320837120000, 777479503808299557861737322705537352847347274483811060001222015582208⟩⟩
  have hm : InCell k c Cells.A.Block036.start Cells.A.Block036.steps := mem_of_lookup (i := 58) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift36 hm) (v := (49/15)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node52 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/200) ≤ (4101376324026441216229915945779299691703745696600441594624269973/7548619492477548884226434360900752099473258530857987792968750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/200))/(9/10) = (61/30) by norm_num,
    show ((477/200 : ℝ)+(111/200))/(9/10) = (49/15) by norm_num]
  linarith only [left52,right52]

private theorem left53 : conjugate Profile.A validA (3623/1800) ≤ (10666782820377912081266868954259617063987763197907507027/22204690857164493317340691844180839452505190917968750000) := by
  let k : Knot := ⟨215974935723897108194215136141236574350679307024596992000000000000000, 549045955880685783302766244988368686315814336990795808011641159680000, 479076003173481959566308911347713340983704062351133079952633215582208⟩
  let c : Step := ⟨176808960462321008650970478964688103801002675675373920111639822791250, ⟨216138801380743767608626528505531898003449169928257536000000000000000, 549375748832325210694626053803688050782963045549621152258132541440000, 478954273515524403728624862642950437822645630284566489967046015582208⟩⟩
  have hm : InCell k c Cells.A.Block064.start Cells.A.Block064.steps := mem_of_lookup (i := 126) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift64 hm) (v := (3623/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right53 : conjugate Profile.A validA (5917/1800) ≤ (4527427436718907489005151501160491985372073262294225777/177235718539973907665855839564741107969961584960937500000) := by
  let k : Knot := ⟨16222700027819282026727844065237041624216427462393856000000000000000, 59407514711782154523871740517154765399617336855317037906646794240000, 782406041193765590481744539162804567585484136078287348672966015582208⟩
  let c : Step := ⟨1411272210607437972236872173435707734712156986005463180362222022022500, ⟨16232941631372198240128556088005499352514543893872640000000000000000, 59441180399377075168002158631115056316387751258478741538052505600000, 782345314038368233889188146505784676281638326082440587409042815582208⟩⟩
  have hm : InCell k c Cells.A.Block035.start Cells.A.Block035.steps := mem_of_lookup (i := 104) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift35 hm) (v := (5917/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node53 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1147/2000) ≤ (32828415163745219050500039446759605652376871445174916111307551469/58398670499885859235325936651664075938150403975732667675781250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/2000))/(9/10) = (3623/1800) by norm_num,
    show ((477/200 : ℝ)+(1147/2000))/(9/10) = (5917/1800) by norm_num]
  linarith only [left53,right53]

private theorem left54 : conjugate Profile.A validA (1793/900) ≤ (1367915439915581863147739425717442213768471658993370019/2739534890971590661319494890381600312548343109130859375) := by
  let k : Knot := ⟨222529561997763484770670830713049520461473823171018752000000000000000, 562172589629796460005028103374077251212981245625018368911296430080000, 474238156696349043616350939143259433074563809491690300248108415582208⟩
  let c : Step := ⟨174512428689511154264870034550653766394566354830270314793221495813125, ⟨222693427654610144185082223077344844114243686074679296000000000000000, 562499052359026183953682029635665148493882628780395368581787811840000, 474118008157507067771455766373123829047765939406599380720889215582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 38) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift65 hm) (v := (1793/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right54 : conjugate Profile.A validA (2977/900) ≤ (560967331358452342895869655333403857938977193341416894/23201080202643041188605239808175016542483113372802734375) := by
  let k : Knot := ⟨15413613347138901168071594266528881088665229375569920000000000000000, 56739540358037709055244394074918626253276072304874391377595596800000, 787316373338302272379900905864989359963274589966126984807263615582208⟩
  let c : Step := ⟨1477943160252073647940215858013865454210604463609205989467296271398125, ⟨15423854950691817381472306289297338816963345807048704000000000000000, 56773417275891550174313198145402729687160487476368034849001308160000, 787252777326642369191362510841528362272917982821368393293049215582208⟩⟩
  have hm : InCell k c Cells.A.Block035.start Cells.A.Block035.steps := mem_of_lookup (i := 25) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift35 hm) (v := (2977/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node54 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (74/125) ≤ (17555703008522004200820809777190081426577391543826545723581932718/30181581885591557077405707423167998271219790194103935284423828125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(74/125))/(9/10) = (1793/900) by norm_num,
    show ((477/200 : ℝ)+(74/125))/(9/10) = (2977/900) by norm_num]
  linarith only [left54,right54]

private theorem left55 : conjugate Profile.A validA (1427/720) ≤ (5543634073197009854304946059577738801361460049518401951/10891023028072059465267584922548739276699261840820312500) := by
  let k : Knot := ⟨225806875134696673058898677998955993516871081244229632000000000000000, 568686159079677981723170416283503780500312849597327623889124065280000, 471842235432559306664519830200829008748241542869625708561247615582208⟩
  let c : Step := ⟨173443573013609665346499495479265262921683949964289328467556640299375, ⟨225970740791543332473310070363251317169640944147890176000000000000000, 569010972515311224758328653800442600770932323374026363847615447040000, 471722822780832402727352809046145451331535426632981733471890815582208⟩⟩
  have hm : InCell k c Cells.A.Block065.start Cells.A.Block065.steps := mem_of_lookup (i := 58) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift65 hm) (v := (1427/720)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right55 : conjugate Profile.A validA (2389/720) ≤ (638250157967132346873664440345168273612139797828081361/27135178864450745404488911324615832516209280761718750000) := by
  let k : Knot := ⟨15024432412128085058844537401327487413336804979376128000000000000000, 55450173893030296161045238465037683419522265999881425032178565120000, 789761770480681955222786539127288642092441671882455961178156415582208⟩
  let c : Step := ⟨1512482186080181124716739675210769061191222254255619486860087332008750, ⟨15034674015681001272245249424095945141634921410854912000000000000000, 55484156004541527781917905620448868148404122113025938775584276480000, 789696688251995335401703435933890546443588897879078777471839615582208⟩⟩
  have hm : InCell k c Cells.A.Block034.start Cells.A.Block034.steps := mem_of_lookup (i := 115) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift34 hm) (v := (2389/720)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node55 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/800) ≤ (31138068302551894679275811116875462238570780176136519485906872243/52624694744975388328742395880357835085723640537140989111328125000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/800))/(9/10) = (1427/720) by norm_num,
    show ((477/200 : ℝ)+(481/800))/(9/10) = (2389/720) by norm_num]
  linarith only [left55,right55]

end SpencerDiscrepancy.WallData.A
