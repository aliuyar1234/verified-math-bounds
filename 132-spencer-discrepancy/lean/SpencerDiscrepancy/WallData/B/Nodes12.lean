import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left96 : conjugate Profile.B validB (1127/900) ≤ (3201412412553556915697938950816049276394798854958660409/1948987123995830361745419572626653063938048000000000000) := by
  rw [conjugate_tail validB (v := (1127/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right96 : conjugate Profile.B validB (3643/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/38845909146754986960523751905938139429852383503778939847335930440451837657684877106196375669924001213443040657314639017739655241827388853046852635446351191657) := by
  apply (conjugate_log_upper validB (v := (3643/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node96 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (629/500) ≤ (5446893968962119705089163809530735779148971696334304808193982313110637024425668016828083241037430928994286272247949504007782088399585328728332851514334106905010253790327515591859265043/2978211440050001717630090347735507699628917598927835055871629317338163409512912492962359078030981381322411708685424003991918777001669417035151109079481609535335329083057766400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/500))/(9/10) = (1127/900) by norm_num,
    show ((477/200 : ℝ)+(629/500))/(9/10) = (3643/900) by norm_num]
  linarith only [left96,right96]

private theorem left97 : conjugate Profile.B validB (109/90) ≤ (3294474040154411236985014296315466806118920762158660409/1885000856393482781102490979736514498396160000000000000) := by
  rw [conjugate_tail validB (v := (109/90)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right97 : conjugate Profile.B validB (184/45) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/43477657740122012787718029343535934923733877178384456174429883275904398535617388904630202792779925895210582919220160480368749134325800924108309605121551191657) := by
  apply (conjugate_log_upper validB (v := (184/45)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node97 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/200) ≤ (6271473540832523474458786475014117709200424444176980891838717536531136291476967694404688433659315016402580330730757828116389703007850313038972963389895679326675691380805609731059265043/3223880673414524511253234109195635372947067876643440511451767066669587004412877126387700508740918769545015103614374647572539634312053800842794163206092779098329534457970688000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/200))/(9/10) = (109/90) by norm_num,
    show ((477/200 : ℝ)+(259/200))/(9/10) = (184/45) by norm_num]
  linarith only [left97,right97]

private theorem left98 : conjugate Profile.B validB (117/100) ≤ (1129178555918421852757363213938294778614347556452886803/607004862930378400153187462282125310951424000000000000) := by
  rw [conjugate_tail validB (v := (117/100)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right98 : conjugate Profile.B validB (413/100) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/7416806056418203117314597643366101782756149531249914347170254682837574604325751795174878553915333174271455414763313620731366427537435321691913820270804937) := by
  apply (conjugate_log_upper validB (v := (413/100)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node98 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/250) ≤ (157108037042848487867473699477024312356144306388280368769038141670132708038503152088766958532426529742825703068344390787490192300544598574721479531307801519046437461886988130517109/75898566819561733046878304671466737849272691737226231838987220885885409901556229182125371755321726146156230252122474156296152727191770929212108782126768201159232507084800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/250))/(9/10) = (117/100) by norm_num,
    show ((477/200 : ℝ)+(333/250))/(9/10) = (413/100) by norm_num]
  linarith only [left98,right98]

private theorem left99 : conjugate Profile.B validB (254/225) ≤ (3480597295356119879559164987314301865567164576558660409/1757028321188787619816633793956237367312384000000000000) := by
  rw [conjugate_tail validB (v := (254/225)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right99 : conjugate Profile.B validB (1877/450) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/54463770916214405892762012825018376192390334889186824924190018600522160096292325361933264843861422045558639396117999173564016921831501517583863544471951191657) := by
  apply (conjugate_log_upper validB (v := (1877/450)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node99 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1369/1000) ≤ (8295731153171185007731922279687777542173054884116275090421372878433857419272314485769883763141729946758368637948351263546583449048433858863932249083406296392432379584161798009459265043/3764330414639550368620211143927112165148652602533405209266437714131790976381568015279926766017705674397853193859100987857086980055933642201876886542370541796266939767796531200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1369/1000))/(9/10) = (254/225) by norm_num,
    show ((477/200 : ℝ)+(1369/1000))/(9/10) = (1877/450) by norm_num]
  linarith only [left99,right99]

private theorem left100 : conjugate Profile.B validB (133/120) ≤ (1175709369718849013400900886688003543476408510052886803/575011729129204609831723165837056028180480000000000000) := by
  rw [conjugate_tail validB (v := (133/120)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right100 : conjugate Profile.B validB (503/120) ≤ (3086118358117165633267845850226371854336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1338529511292188220504357469385522610173054490971343062581336722022179943712919232690089454341838325346741370097863852415348079427827482143983789829417) := by
  apply (conjugate_log_upper validB (v := (503/120)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node100 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/80) ≤ (206584334024701943256808364939499698455405764054812533140088462222844610763604796808633602129876270631850162438788887707685887067640868680834917431403640030280516124515055283283/90829552916649636393039510403491588909065192987442933417224131454329678365271154798183685301219777610003295056411941318471032456458342637254856552157228138737303552000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/80))/(9/10) = (133/120) by norm_num,
    show ((477/200 : ℝ)+(111/80))/(9/10) = (503/120) by norm_num]
  linarith only [left100,right100]

private theorem left101 : conjugate Profile.B validB (979/900) ≤ (3573658922956974200846240332813719395291286483758660409/1693042053586440039173705201066098801770496000000000000) := by
  rw [conjugate_tail validB (v := (979/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right101 : conjugate Profile.B validB (3791/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/60957659833674092560182909881452253546787060509216103914215509003310115985334102391795455310449234338482094351730092755686134196363142039997960514147151191657) := by
  apply (conjugate_log_upper validB (v := (3791/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node101 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (703/500) ≤ (9531215974952344023140089812448279899451560490077738043409230667250543905415559971689166751895248118769537269844433028866854297751950128238520382015014193779947630197039892148659265043/4059731386260336608128133237259439970758590873041815163191521460028790150369454180781925540875816777608278607277380281548617140396411298832504722769155174995210139702709452800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/500))/(9/10) = (979/900) by norm_num,
    show ((477/200 : ℝ)+(703/500))/(9/10) = (3791/900) by norm_num]
  linarith only [left101,right101]

private theorem left102 : conjugate Profile.B validB (1921/1800) ≤ (3620189736757401361489778005563428160153347437358660409/1661048919785266248852240904621029518999552000000000000) := by
  rw [conjugate_tail validB (v := (1921/1800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right102 : conjugate Profile.B validB (7619/1800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/64489418724400699949446178526267929069579598491532171532206616804181457646106051742969788688242208483549655985794151711738667293094611857624088998984751191657) := by
  apply (conjugate_log_upper validB (v := (7619/1800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node102 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2849/2000) ≤ (10213835208277658549425181418490020502214894538737003848658998505165801224401703246486254656208690211014159485148174479373761759714494438385392300755565963724988482131278939218259265043/4213782867337620019304176137960636271159712866007322958567493411234750272869209192184115193315377207007083887079167723867896063743140253055886744836403500821175363990165913600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2849/2000))/(9/10) = (1921/1800) by norm_num,
    show ((477/200 : ℝ)+(2849/2000))/(9/10) = (7619/1800) by norm_num]
  linarith only [left102,right102]

private theorem left103 : conjugate Profile.B validB (157/150) ≤ (1222240183519276174044438559437712308338469463652886803/543018595328030819510258869391986745409536000000000000) := by
  rw [conjugate_tail validB (v := (157/150)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right103 : conjugate Profile.B validB (319/75) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/10398686515096804799616558568081422284883439228182317139847788500561003672958075316736332791795717510344297881487731765717323981775676072681441469870804937) := by
  apply (conjugate_log_upper validB (v := (319/75)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node103 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1443/1000) ≤ (1667979077853028667672449798935932472620999789360239937171143549051786086885695890673999558350239902213447303372185375699241986219387592331822063427769809312529109152677638513619763/666370419187374838484336067194141989325072126697434031149410950553057739555317260284959388860236865507684487582517321843809971314285015675686669995191129828298989659750400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1443/1000))/(9/10) = (157/150) by norm_num,
    show ((477/200 : ℝ)+(1443/1000))/(9/10) = (319/75) by norm_num]
  linarith only [left103,right103]

end SpencerDiscrepancy.WallData.B
