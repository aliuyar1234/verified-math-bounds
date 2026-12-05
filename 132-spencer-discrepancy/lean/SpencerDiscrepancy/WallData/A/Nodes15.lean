import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left120 : conjugate Profile.A validA (953/960) ≤ (3168571372910320094160983752594806736525852965309254253/1277003336717437544497769408469049150013440000000000000) := by
  rw [conjugate_tail validA (v := (953/960)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right120 : conjugate Profile.A validA (827/192) ≤ (88704068633213619538661607869625243960049632307684657/67182046580934828970938804709039097840016610656738281250) := by
  let k : Knot := ⟨969751836416753956379919655888341148227899605647360000000000000000, 4491261803805051355172613910887045012066797967331341174728294400000, 1025219722429587314726571890995757236472870215679140119842860415582208⟩
  let c : Step := ⟨19258181263958115867671913565077489745076652727870305351697949583601875, ⟨970391936638811219717464157311369756246531882614784000000000000000, 4494018939544211405334143437367840648274675417586497475691151360000, 1025167929862679569065983948196873527259294019025227179914898815582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 3) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (827/192)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node120 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (4773/3200) ≤ (170666586650179024632412827443527018069373866838956913310078366162479/61871195784402205488736049725301024084301626356354252800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(4773/3200))/(9/10) = (953/960) by norm_num,
    show ((477/200 : ℝ)+(4773/3200))/(9/10) = (827/192) by norm_num]
  linarith only [left120,right120]

private theorem left121 : conjugate Profile.A validA (7129/7200) ≤ (9520379691363738526921052293532510823771931503927762759/3821094139541914902297837613001406669651968000000000000) := by
  rw [conjugate_tail validA (v := (7129/7200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right121 : conjugate Profile.A validA (31031/7200) ≤ (99688182703574598938460987918352313653814530451565161/76102485575963597919143122486609687541947175445556640625) := by
  let k : Knot := ⟨962710733974124059666930140235026460022944559005696000000000000000, 4460924095460829344019074165628237850276544660535067688136867840000, 1025791585099243477760263602239696269602408348940708599120735615582208⟩
  let c : Step := ⟨19391364031811664984496629568946110706150048741907527197046354478587500, ⟨963350834196181323004474641658055068041576835973120000000000000000, 4463682768674357700816971092191075096689141454929856629099724800000, 1025739434353267809255423682395924625761375222921273405948767615582208⟩⟩
  have hm : InCell k c Cells.A.Block003.start Cells.A.Block003.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift3 hm) (v := (31031/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node121 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11951/8000) ≤ (5808742423409254106787340517707742028539469316109547913358067031193249/2097151603591440924760627861060304461795569190990577664000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11951/8000))/(9/10) = (7129/7200) by norm_num,
    show ((477/200 : ℝ)+(11951/8000))/(9/10) = (31031/7200) by norm_num]
  linarith only [left121,right121]

private theorem left122 : conjugate Profile.A validA (197/200) ≤ (1061078981847699446199694929447632450240075191103084751/422362488702346604434099598687769456541696000000000000) := by
  rw [conjugate_tail validA (v := (197/200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right122 : conjugate Profile.A validA (863/200) ≤ (39357193062880925361639396499071849491238948475507417/30526123756525357614054275011662818650403073242187500000) := by
  let k : Knot := ⟨947348328644749739565862106082339867575769911787520000000000000000, 4394673644561601894515359488810008481222083359607807217028300800000, 1027053147142998609307543435382000858505220621161592676290604415582208⟩
  let c : Step := ⟨19688662710388914020748357779641152193250929245094810082103221786252500, ⟨947988428866807002903406607505368475594402188754944000000000000000, 4397435709519673195298925658339228781338255386284433725991157760000, 1027000196847912318721344842356637683212646063848159901729631615582208⟩⟩
  have hm : InCell k c Cells.A.Block003.start Cells.A.Block003.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift3 hm) (v := (863/200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node122 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2997/2000) ≤ (8115082835246410758086219333321789654349264528062671824679115084263/2905696634845639531136887926605713439529453508676812800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2997/2000))/(9/10) = (197/200) by norm_num,
    show ((477/200 : ℝ)+(2997/2000))/(9/10) = (863/200) by norm_num]
  linarith only [left122,right122]

private theorem left123 : conjugate Profile.A validA (3509/3600) ≤ (331323211281393379087919258897277741687523005238888371/129710307444121672935345308226446965080064000000000000) := by
  rw [conjugate_tail validA (v := (3509/3600)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right123 : conjugate Profile.A validA (15571/3600) ≤ (1589921084085440060165398847889095627058068366704339451/1272956030729171456459041490717598632525889299926757812500) := by
  let k : Knot := ⟨918543818652172889376359542046052506737317448253440000000000000000, 4270231883253310317723538908087848574141254691845266281699737600000, 1029471656173991743748235233976256976438328796214121401290796415582208⟩
  let c : Step := ⟨20272295971627706626261366078171496066430843497050309706265160428584375, ⟨919183918874230152713904043469081114755949725220864000000000000000, 4273000450390480540453017208838315927021496364602826678662594560000, 1029417136267304129846656216086492149350200658930495220224044415582208⟩⟩
  have hm : InCell k c Cells.A.Block003.start Cells.A.Block003.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift3 hm) (v := (15571/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node123 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (6031/4000) ≤ (845314499590019831298403974058489600513414548114060044101730811952633/297694731180851664785487364996278007875321743878520832000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(6031/4000))/(9/10) = (3509/3600) by norm_num,
    show ((477/200 : ℝ)+(6031/4000))/(9/10) = (15571/3600) by norm_num]
  linarith only [left123,right123]

private theorem left124 : conjugate Profile.A validA (217/225) ≤ (1381005059670217281614580378716202423673665369132537537/531705061919705370049018784134856980824064000000000000) := by
  rw [conjugate_tail validA (v := (217/225)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right124 : conjugate Profile.A validA (1951/450) ≤ (396838108798042647666251541673441188962121651702745019/327980829779315918334138329107526768828515694000244140625) := by
  let k : Knot := ⟨889739308659596039186856978009765145898864984719360000000000000000, 4145493063799852150068787486983532496726232595044489698371174400000, 1031963047811009932972578505311399392999530046279121154687839615582208⟩
  let c : Step := ⟨20892864462876124788132114466997914079761566790928279599583492525826875, ⟨890379408881653302524401479432793753917497261686784000000000000000, 4148268328991570028064507265626996463420703475507764783334031360000, 1031906858959853301408451660427254995348550784482292908665286015582208⟩⟩
  have hm : InCell k c Cells.A.Block003.start Cells.A.Block003.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift3 hm) (v := (1951/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node124 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1517/1000) ≤ (3631171280669776557219164368293718550726767053211756788191874660131383/1257657841904551135528817048819451336761870628765145497600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1517/1000))/(9/10) = (217/225) by norm_num,
    show ((477/200 : ℝ)+(1517/1000))/(9/10) = (1951/450) by norm_num]
  linarith only [left124,right124]

private theorem left125 : conjugate Profile.A validA (1699/1800) ≤ (9784359998753746926806870936998141879270638447927762759/3642608468554755740779366589698072622661632000000000000) := by
  rw [conjugate_tail validA (v := (1699/1800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right125 : conjugate Profile.A validA (7841/1800) ≤ (3160252175808214623618578213767291269592240752877038277/2783365254694199252808754378934379052712879935546875000000) := by
  let k : Knot := ⟨835970890006785918833118858475362072333753719455744000000000000000, 3911820647274509589765310293980356490111019134181142689491189760000, 1036825177301308303826537889857425383647558785652932510040927615582208⟩
  let c : Step := ⟨22163060969193255744453703400751483746956621618834816646927690216805000, ⟨836610990228843182170663359898390680352385996423168000000000000000, 3914608983986363405044441952241544167861971007746159854454046720000, 1036765572409112400535126081708157941957918792968896553920966015582208⟩⟩
  have hm : InCell k c Cells.A.Block002.start Cells.A.Block002.steps := mem_of_lookup (i := 50) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift2 hm) (v := (7841/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node125 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (3071/2000) ≤ (3411197987120942097231248975418553122894899525106847170852875264740963/1142473061149119526818058892090656535538917195768502681600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(3071/2000))/(9/10) = (1699/1800) by norm_num,
    show ((477/200 : ℝ)+(3071/2000))/(9/10) = (7841/1800) by norm_num]
  linarith only [left125,right125]

private theorem left126 : conjugate Profile.A validA (277/300) ≤ (3300561526605324294103893074327622264275206437309254253/1187760501223857963738533896817382126518272000000000000) := by
  rw [conjugate_tail validA (v := (277/300)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right126 : conjugate Profile.A validA (1313/300) ≤ (174913288258860775511098163794815742905017905247009939/164174710396150134258699118433454536999027111938476562500) := by
  let k : Knot := ⟨784762872242204851829558744633073430843171562061824000000000000000, 3688223914606245225824622282130523969969067401215350932462632960000, 1041739519018296545663734581014688191686761414191652596276473215582208⟩
  let c : Step := ⟨23530887288153327850875687916065176177826330795612951237131594926241875, ⟨785402972464262115167103246056102038861803839029248000000000000000, 3691025462903684785944675725957621196287155129950657761425489920000, 1041676235521398987661250119245498564653218607784568447334034815582208⟩⟩
  have hm : InCell k c Cells.A.Block001.start Cells.A.Block001.steps := mem_of_lookup (i := 98) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift1 hm) (v := (1313/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node126 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (777/500) ≤ (1085928716145300345620202104268684665659756996697409030581058741983851/351575330974093585030234987903812989172622613995113676800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/500))/(9/10) = (277/300) by norm_num,
    show ((477/200 : ℝ)+(777/500))/(9/10) = (1313/300) by norm_num]
  linarith only [left126,right126]

private theorem left127 : conjugate Profile.A validA (397/450) ≤ (10136333741940424793321295794952316619935581039927762759/3404627573905210192088071891960293893341184000000000000) := by
  rw [conjugate_tail validA (v := (397/450)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right127 : conjugate Profile.A validA (994/225) ≤ (390413870863965918250540448351977372545618222831651269/416222345592590768757587767838107560498872350158691406250) := by
  let k : Knot := ⟨691948340043901667885606038293925268141491401785344000000000000000, 3280126154650434559907330231319863462107659939183454460848373760000, 1051477403871994017910788130818596423904037849729978221544287615582208⟩
  let c : Step := ⟨26513979669902042665702395268690406817057538292806101428650621557068750, ⟨692588440265958931223150539716953876160123678752768000000000000000, 3282953881032325990443315907349909587069463863414992201811230720000, 1051406097706202857853844732431187495046288127227526590841695615582208⟩⟩
  have hm : InCell k c Cells.A.Block000.start Cells.A.Block000.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift0 hm) (v := (994/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node127 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1591/1000) ≤ (16908841078893572705748901455993272517340657851284644002759453763722949/5109851237668423742987706181259391121184978022895190016000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1591/1000))/(9/10) = (397/450) by norm_num,
    show ((477/200 : ℝ)+(1591/1000))/(9/10) = (994/225) by norm_num]
  linarith only [left127,right127]

end SpencerDiscrepancy.WallData.A
