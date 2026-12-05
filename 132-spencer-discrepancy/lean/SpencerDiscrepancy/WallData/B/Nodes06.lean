import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left48 : conjugate Profile.B validB (419/200) ≤ (8442863472772303291756139076209344113048572995357177/20641931018049436117158106482074977933626848876953125) := by
  let k : Knot := ⟨596721349349654307492231599858248063160575297805352960000000000000000, 1559002004934789947216291219542270277017031139428705510428246016000000, 1582277277410504059345981061217139460027091911318120566792591259992064⟩
  let c : Step := ⟨608765374444944760152969372610766714681550232176820933681151533248675, ⟨597109587052549333066397007535449265543893824349143040000000000000000, 1559815396961338166195035314027109998032362312888282453412675584000000, 1581964302001272373103062229921333708759580681524894674257909659992064⟩⟩
  have hm : InCell k c Cells.B.Block043.start Cells.B.Block043.steps := mem_of_lookup (i := 33) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift43 hm) (v := (419/200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right48 : conjugate Profile.B validB (641/200) ≤ (598317030990692677901989997526180231570190915452811/18149173967576967098672714048340400582841841943359375) := by
  let k : Knot := ⟨63719512987646072359897535020647341162153168999546880000000000000000, 229116025741637397121328787644086986568086939713601411479502848000000, 2420409796300364945614910932084628813025775422541308409261004699992064⟩
  let c : Step := ⟨3746748341327289482716305181400165130434006208521107124285285655200895, ⟨63768042700507950556668210980297491460067984817520640000000000000000, 229271564126952281970892799295822759956797393274105591752556544000000, 2420169013860889755663316310301495234079667649557514551374059419992064⟩⟩
  have hm : InCell k c Cells.B.Block018.start Cells.B.Block018.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift18 hm) (v := (641/200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node48 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (999/2000) ≤ (1599233713760696620509892714094990853440353824537656861662318372/3256492165072032649407481084012897466086041053023833616259765625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(999/2000))/(9/10) = (419/200) by norm_num,
    show ((477/200 : ℝ)+(999/2000))/(9/10) = (641/200) by norm_num]
  linarith only [left48,right48]

private theorem left49 : conjugate Profile.B validB (1867/900) ≤ (77636963007335583287463323052835535579896771645870843/182447980526401843267846383301544662631883240966796875) := by
  let k : Knot := ⟨616133234494405586200501983718308182326501624994856960000000000000000, 1599475690013786169419205116639623981313889060014464127169724416000000, 1566768073203673175358128369723096035286043282404901772774021019992064⟩
  let c : Step := ⟨597855420733223009420132163712267871728049423693359629968019449965125, ⟨616521472197300611774667391395509384709820151538647040000000000000000, 1600281109967673479965185242332880095891521091397151244874153984000000, 1566460706765271569846829792625927133589514288298757846649477019992064⟩⟩
  have hm : InCell k c Cells.B.Block043.start Cells.B.Block043.steps := mem_of_lookup (i := 83) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift43 hm) (v := (1867/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right49 : conjugate Profile.B validB (2903/900) ≤ (18685657639056839472831364887608083465675774751411984/597493402802675266938930785245521465594719457275390625) := by
  let k : Knot := ⟨60662141077347745963344949562687872393519772467200000000000000000000, 219285450628748524879080521864737489551044764431656545157120000000000, 2435921312883089414559798671452722528055285035084766666077706139992064⟩
  let c : Step := ⟨3915797463882877829891970965546933078091301084842872906305633122424350, ⟨60710670790209624160115625522338022691434588285173760000000000000000, 219441985502899096800500130822961189625230807443125389750173696000000, 2435669666607452318024374726560793874609651328735887888895907739992064⟩⟩
  have hm : InCell k c Cells.B.Block017.start Cells.B.Block017.steps := mem_of_lookup (i := 74) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift17 hm) (v := (2903/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node49 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/500) ≤ (1526829863263436710878612295991335588166972910873449355650718814/3008184525954372617415530890649234304829051609411456682373046875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/500))/(9/10) = (1867/900) by norm_num,
    show ((477/200 : ℝ)+(259/500))/(9/10) = (2903/900) by norm_num]
  linarith only [left49,right49]

private theorem left50 : conjugate Profile.B validB (3697/1800) ≤ (79380037509018874276216703493916416143130051943214593/179358647756837970006305596306541607656525708642578125) := by
  let k : Knot := ⟨635933357342051890482937775255569503875746478728151040000000000000000, 1640351783836245452398141155624975350698719587193088995055632384000000, 1551224657622748986055302796628400799118313398225463599551682459992064⟩
  let c : Step := ⟨587732127850486667244173783152464287617990238957968285938573390158115, ⟨636321595044946916057103182932770706259065005271941120000000000000000, 1641149214024928506760092093043688547097448919988451696760061952000000, 1550922495721046984112606891429576093319901468986693515460679579992064⟩⟩
  have hm : InCell k c Cells.B.Block044.start Cells.B.Block044.steps := mem_of_lookup (i := 6) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift44 hm) (v := (3697/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right50 : conjugate Profile.B validB (5843/1800) ≤ (378041363892401855196376313767248906182332527606941/12745103904528702622467589326915660243092709375000000) := by
  let k : Knot := ⟨57750358305635054157104391983678854518630823388774400000000000000000, 209863324399378529441603434942472120491352783112771196933898240000000, 2451361727764945936697080300791752900390870592420466784955996059992064⟩
  let c : Step := ⟨4092856959251159347378698065506689296802283499950597188211597701563520, ⟨57798888018496932353875067943329004816545639206748160000000000000000, 210020851176517380149291704482332039082958566422686152246951936000000, 2451098702871546666628440373936006393550864344566170959410042779992064⟩⟩
  have hm : InCell k c Cells.B.Block017.start Cells.B.Block017.steps := mem_of_lookup (i := 14) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift17 hm) (v := (5843/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node50 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1073/2000) ≤ (579235587641546205695056733732825823705940695360220989015830063/1103916050780334391857276800655642984022966843701069287812500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1073/2000))/(9/10) = (3697/1800) by norm_num,
    show ((477/200 : ℝ)+(1073/2000))/(9/10) = (5843/1800) by norm_num]
  linarith only [left50,right50]

private theorem left51 : conjugate Profile.B validB (61/30) ≤ (9025042059213075433783378327068486377457694859107177/19612499474878422732649316445100080287854380908203125) := by
  let k : Knot := ⟨656121717892593220339538974470032027808309859005235200000000000000000, 1681613272771018167508442972646103849937558220546429058725969920000000, 1535636699494875258262525513915829940574470156372312263265556379992064⟩
  let c : Step := ⟨578405701297313160229800841236637942389826251678201139313701378256595, ⟨656509955595488245913704382147233230191628385549025280000000000000000, 1682402690189193976665304617677323031484234309859167268910399488000000, 1535339332448941474335107187709975139034487583738135007612835739992064⟩⟩
  have hm : InCell k c Cells.B.Block044.start Cells.B.Block044.steps := mem_of_lookup (i := 58) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift44 hm) (v := (61/30)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right51 : conjugate Profile.B validB (49/15) ≤ (453695857416756853384554157194236685456303477175103/16129731544868085481231464173494980987971928271484375) := by
  let k : Knot := ⟨54935634959646118744405186323970137239571505946296320000000000000000, 200697413193744298014296841636403548558831023341240090856783872000000, 2466968649714781695877381399514911013771278455156202166890731419992064⟩
  let c : Step := ⟨4281236987721672107012850929035733540988876040488419362354790429973705, ⟨54984164672507996941175862283620287537486321764270080000000000000000, 200855942550967650856717006392108938365504021630067138329837568000000, 2466693518696638678683625831366454592918267075453324762236262299992064⟩⟩
  have hm : InCell k c Cells.B.Block016.start Cells.B.Block016.steps := mem_of_lookup (i := 84) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift16 hm) (v := (49/15)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node51 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/200) ≤ (383634691151097794068300452583312398994154041971169140103984676/707094405297162425259601504008379925570537868222106995826171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/200))/(9/10) = (61/30) by norm_num,
    show ((477/200 : ℝ)+(111/200))/(9/10) = (49/15) by norm_num]
  linarith only [left51,right51]

private theorem left52 : conjugate Profile.B validB (3623/1800) ≤ (41592819190430169678136198572222673340183365085083859/86957834558157811985569420505734909645393954394531250) := by
  let k : Knot := ⟨676698316146029575770305581361695754124191765826109440000000000000000, 1723242779583720854779305355860607638805430031523505143780737024000000, 1519992241678737070354551748704207867729428383568736013825546139992064⟩
  let c : Step := ⟨569896280746108692792139821024112379217251503114423454598914744436060, ⟨677086553848924601344470989038896956507510292369899520000000000000000, 1724024155076079146148817048042702423671977758146796810605166592000000, 1519699249453532481162436797692086048608951225529382770651371419992064⟩⟩
  have hm : InCell k c Cells.B.Block044.start Cells.B.Block044.steps := mem_of_lookup (i := 111) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift44 hm) (v := (3623/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right52 : conjugate Profile.B validB (5917/1800) ≤ (18221987831995938605965786534435287612119021338521359/683272690718451905812359342404836169561370975292968750) := by
  let k : Knot := ⟨52266500752242817922018008543211870854256635957739520000000000000000, 191950658742183688981021770546685820097627081307980514398830592000000, 2482449276447406401586028215228860993158149205329755506605496219992064⟩
  let c : Step := ⟨4477969893735141615296290785339185904286412604058585569992218810893540, ⟨52315030465104696118788684502862021152171451775713280000000000000000, 192110182545960061177609428594763969119459420192870670991884288000000, 2482161502512067033370704794093122322439946623434199024338933659992064⟩⟩
  have hm : InCell k c Cells.B.Block016.start Cells.B.Block016.steps := mem_of_lookup (i := 29) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift16 hm) (v := (5917/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node52 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1147/2000) ≤ (2986861428354806520147604977945807409965130450544527137511084/5323341905419683624174080276429235191009556693238776404296875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1147/2000))/(9/10) = (3623/1800) by norm_num,
    show ((477/200 : ℝ)+(1147/2000))/(9/10) = (5917/1800) by norm_num]
  linarith only [left52,right52]

private theorem left53 : conjugate Profile.B validB (1793/900) ≤ (42648302651086596886777343634554749145332748254380734/85809349552005713298011539006828837776049825341796875) := by
  let k : Knot := ⟨697274914399465931201072188253359480440073672646983680000000000000000, 1764449045020665674812713938973385802998255294725205950755504128000000, 1504566480334481589359328500388844928284319966001451931233884059992064⟩
  let c : Step := ⟨562369445046663940549499117286884935090091304401017953817874179032330, ⟨697663152102360956775237595930560682823392199190773760000000000000000, 1765222490892487061131086018723959122827718736802153067179933696000000, 1504277357768397151771206102054160795327808036434323308286515099992064⟩⟩
  have hm : InCell k c Cells.B.Block045.start Cells.B.Block045.steps := mem_of_lookup (i := 36) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift45 hm) (v := (1793/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right53 : conjugate Profile.B validB (2977/900) ≤ (18079400204796032017352384419107115006017911999927609/715146090416670953609620812246093705124769072460937500) := by
  let k : Knot := ⟨49694425970563273493172182681753905064771397605130240000000000000000, 183469027388934532097069455331836213836421992010632184886984704000000, 2498057959454351751342963326066183812918211034823976148705679259992064⟩
  let c : Step := ⟨4686858857392587034710811154480909671415729698984444660166979586464840, ⟨49742955683425151689942858641404055362686213423104000000000000000000, 183629553843618613628315265531142884131089374456736129640038400000000, 2497756761400372200767903625335588978690228488936593202247833499992064⟩⟩
  have hm : InCell k c Cells.B.Block015.start Cells.B.Block015.steps := mem_of_lookup (i := 104) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift15 hm) (v := (2977/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node53 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (74/125) ≤ (2456820307132417356206144099960507412467878594171446146437798811/4233520677452472892963014691922438967146508154262650532988281250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(74/125))/(9/10) = (1793/900) by norm_num,
    show ((477/200 : ℝ)+(74/125))/(9/10) = (2977/900) by norm_num]
  linarith only [left53,right53]

private theorem left54 : conjugate Profile.B validB (1427/720) ≤ (43198384846324099741376772710904555781543617468677609/85275287602307046370884080993043337911137469726562500) := by
  let k : Knot := ⟨707757332377631621703538195537791944789673889329315840000000000000000, 1785280017698710282076222062535139361431856556556301499015102464000000, 1496783763077343993144923155223987184441738293233272268945561499992064⟩
  let c : Step := ⟨558869358822486769838909655173246800578520939199221867900993771639800, ⟨708145570080526647277703603214993147172992415873105920000000000000000, 1786049462821426308981829668175867786041135042469073316879532032000000, 1496496439958081505359557082262286842083938395029677983457023899992064⟩⟩
  have hm : InCell k c Cells.B.Block045.start Cells.B.Block045.steps := mem_of_lookup (i := 63) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift45 hm) (v := (1427/720)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right54 : conjugate Profile.B validB (2389/720) ≤ (4499864504200413170328736189373890976883186028634246/182828824889307294748004537807210305120978366845703125) := by
  let k : Knot := ⟨48481183149016318573905283690500147616901002155786240000000000000000, 179449527431872966281998495417767252768354046140443038060642304000000, 2505675693183034049863320327302725854422875722687224265786726299992064⟩
  let c : Step := ⟨4792827137290900670446693207012368978313200738139926985290616745954520, ⟨48505448005447257672290621670325222765858410064773120000000000000000, 179530037798495669778828862591545085306155791694867349637169152000000, 2505521689163419140474951086950531929500382066632126570498037659992064⟩⟩
  have hm : InCell k c Cells.B.Block015.start Cells.B.Block015.steps := mem_of_lookup (i := 78) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift15 hm) (v := (2389/720)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node54 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/800) ≤ (634813270777769625509542076986772144750262136558017733512512789/1075573682611324886687777157945956063124013613848681162207031250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/800))/(9/10) = (1427/720) by norm_num,
    show ((477/200 : ℝ)+(481/800))/(9/10) = (2389/720) by norm_num]
  linarith only [left54,right54]

private theorem left55 : conjugate Profile.B validB (1183/600) ≤ (540293083465840665151468832875174204342250858548489/1046508227153709678117138163084072252420640820312500) := by
  let k : Knot := ⟨718239750355797312206004202822224409139274106011648000000000000000000, 1806003289671315890774387100880411363239652424709953647594700800000000, 1489048489037093140092366570318161174217553094478928040631408539992064⟩
  let c : Step := ⟨555539280685794855111533090381475168858242708622110077208717414073240, ⟨718627988058692337780169610499425611522592632555438080000000000000000, 1806768758413728132031183444660853787365871702519906854259130368000000, 1488762877960945054011782742554703893458250428235639233513461659992064⟩⟩
  have hm : InCell k c Cells.B.Block045.start Cells.B.Block045.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift45 hm) (v := (1183/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right55 : conjugate Profile.B validB (1997/600) ≤ (3984353731946060039911481391325671012392806302232177/166286188259365196929327723745493065978385909814453125) := by
  let k : Knot := ⟨47267940327469363654638384699246390169030606706442240000000000000000, 175417651080443438187284753430617430655443937114952064674299904000000, 2513466305088963284056941592400444515260032826659897396548802459992064⟩
  let c : Step := ⟨4904060263171091349364573384089710248508282732756411115999003694842435, ⟨47292205183900302753023722679071465317988014615429120000000000000000, 175498411719044794144954662615486891561605160065634536890826752000000, 2513308726905705668511060222799085616360574443966939082726512539992064⟩⟩
  have hm : InCell k c Cells.B.Block015.start Cells.B.Block015.steps := mem_of_lookup (i := 28) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift15 hm) (v := (1997/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node55 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1221/2000) ≤ (116743424645325006075177514662921222447373017309328037821925149/194485015668684253283433198986367376384069903812521862925781250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1221/2000))/(9/10) = (1183/600) by norm_num,
    show ((477/200 : ℝ)+(1221/2000))/(9/10) = (1997/600) by norm_num]
  linarith only [left55,right55]

end SpencerDiscrepancy.WallData.B
