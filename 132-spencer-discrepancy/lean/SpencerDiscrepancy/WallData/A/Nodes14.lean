import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left112 : conjugate Profile.A validA (1613/1600) ≤ (1046413409214921201761593893699541836045702583103084751/432278359312744335629570211093510236930048000000000000) := by
  rw [conjugate_tail validA (v := (1613/1600)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right112 : conjugate Profile.A validA (6867/1600) ≤ (3041979518057023959838433287214135802787191598837109/2196866373409921340067720693855162771696473632812500000) := by
  let k : Knot := ⟨1016479152626934180020668259769429533588055824269312000000000000000, 4692172055387329564354822043593631131878744881994509673016852480000, 1021521269438505927638066600647579092820146099741903806664748415582208⟩
  let c : Step := ⟨18420081700547537654171892934712584861707675151150613193340531371077500, ⟨1017119252848991443358212761192458141606688101236736000000000000000, 4694919247611991944185952988938622526812883028427895221979709440000, 1021471730839775048816867902412946803673128783490465897464671615582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 76) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (6867/1600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node112 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (23643/16000) ≤ (575978208682295180192438329634620414991522916377605781129196565513/214022979336397337185572721421189693490324653427916800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23643/16000))/(9/10) = (1613/1600) by norm_num,
    show ((477/200 : ℝ)+(23643/16000))/(9/10) = (6867/1600) by norm_num]
  linarith only [left112,right112]

private theorem left113 : conjugate Profile.A validA (181/180) ≤ (9432386255567069060292446079043967138605695855927762759/3880589363204301289470661287435851351982080000000000000) := by
  rw [conjugate_tail validA (v := (181/180)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right113 : conjugate Profile.A validA (773/180) ≤ (800676159292761156569899412226337793218098186171505663/582836429056913289916653553152958528288770242614746093750) := by
  let k : Knot := ⟨1008157849740189756632589741270057629345836223692800000000000000000, 4656446400096884672495392178369756293795110366634227072499712000000, 1022167969592486974945530556233299851183232571080370723098668415582208⟩
  let c : Step := ⟨18563771737065033845630657254573216767981849300820738102809805722915625, ⟨1008797949962247019970134242693086237364468500660224000000000000000, 4659195331024348243135775170627233023351377122576857549462568960000, 1022118044556650312061526277375390162809615637074353674653740415582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 63) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (773/180)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node113 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/25) ≤ (4407723965511300436852765303995893429688035746021650956577668877130927/1631126432558710343609505494482687114322394667915149312000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/25))/(9/10) = (181/180) by norm_num,
    show ((477/200 : ℝ)+(37/25))/(9/10) = (773/180) by norm_num]
  linarith only [left113,right113]

private theorem left114 : conjugate Profile.A validA (14443/14400) ≤ (9447051828199847304730547114792057752800068463927762759/3870673492593903558275190675030110571593728000000000000) := by
  rw [conjugate_tail validA (v := (14443/14400)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right114 : conjugate Profile.A validA (61877/14400) ≤ (400059037971665254285951562289387699565221431680870019/293532935304660380622320165141957364181310691284179687500) := by
  let k : Knot := ⟨1000476647075502596582055724193714333122248900083712000000000000000, 4623448729816645476041463090715641130886379298342928868945428480000, 1022769419518010293958906338151896730268103988385857115918380415582208⟩
  let c : Step := ⟨18698482581548784260016853811096747434000600309128311916741521627922500, ⟨1001116747297559859919600225616742941140881177051136000000000000000, 4626199277784324475633650092866524176749257277868557873908285440000, 1022719132193527029688446000163782412077779476403430999907577215582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (61877/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node114 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (23717/16000) ≤ (5558227668292011211865127105231086852389182457370496584036752379702179/2048455964744567448113324546203791895213328177080703385600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23717/16000))/(9/10) = (14443/14400) by norm_num,
    show ((477/200 : ℝ)+(23717/16000))/(9/10) = (61877/14400) by norm_num]
  linarith only [left114,right114]

private theorem left115 : conjugate Profile.A validA (28849/28800) ≤ (556140271442131554526446919568594297641014986348691927/227395032781688511333967962872190598905856000000000000) := by
  rw [conjugate_tail validA (v := (28849/28800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right115 : conjugate Profile.A validA (123791/28800) ≤ (3199422651351704635943996072200574082343084963228600777/2356817969162190325755084817013618749366486420898437500000) := by
  let k : Knot := ⟨996636045743159016556788715655542685010455238279168000000000000000, 4606942598204593511720274201625033742099131551503804439168286720000, 1023071783965889234524229269134617478334290367367424911793401215582208⟩
  let c : Step := ⟨18766599265309394231133532674156837978761547695555569799327889873962500, ⟨997276145965216279894333217078571293029087515246592000000000000000, 4609693959098825645040603490943304981133389505502948452131143680000, 1023021313449761190810537611848663599878358073998743906213113215582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 45) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (123791/28800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node115 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (47471/32000) ≤ (328399236916680865385410287836667105557218103467649462260826688959683/120781462514062039559515630010679214535121736292548608000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(47471/32000))/(9/10) = (28849/28800) by norm_num,
    show ((477/200 : ℝ)+(47471/32000))/(9/10) = (123791/28800) by norm_num]
  linarith only [left115,right115]

private theorem left116 : conjugate Profile.A validA (2401/2400) ≤ (1313580091744082403049930327716249946826938924327053/535993005967444929484897967877880020992000000000000) := by
  rw [conjugate_tail validA (v := (2401/2400)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right116 : conjugate Profile.A validA (10319/2400) ≤ (88844937669494154113296541485358865063240351898309657/65706587901394286034223016419443314000490179626464843750) := by
  let k : Knot := ⟨992795444410815436531521707117371036898661576474624000000000000000, 4590431578658923412301969879739609340794684705888816713391144960000, 1023375252405951653067224687076489837073511424995761027892063615582208⟩
  let c : Step := ⟨18835231202979537685223725291819507183719088089895297081824103159725625, ⟨993435544632872699869066208540399644917293853442048000000000000000, 4593183755446899787093756159045120395151930948985426582354001920000, 1023324597312465287275090692937515421118421288317366066090028415582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 39) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (10319/2400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node116 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11877/8000) ≤ (345999732362899487375436358280641131286144087846134663752245123361/126993440775706979093215826531391023471083912259174400000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11877/8000))/(9/10) = (2401/2400) by norm_num,
    show ((477/200 : ℝ)+(11877/8000))/(9/10) = (10319/2400) by norm_num]
  linarith only [left116,right116]

private theorem left117 : conjugate Profile.A validA (1151/1152) ≤ (9469050187149014671387698668414193674091627375927762759/3855799686678306961481984756421499401011200000000000000) := by
  rw [conjugate_tail validA (v := (1151/1152)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right117 : conjugate Profile.A validA (24773/5760) ≤ (3197457935635402487574829013676606678547740516438757027/2374121811949144861586787784299286206473686958496093750000) := by
  let k : Knot := ⟨988954843078471856506254698579199388786867914670080000000000000000, 4573915653297903944636316526826708550017111232058602619614003200000, 1023679833208098168978172047535995588195630300727722396907154815582208⟩
  let c : Step := ⟨18904384315992849390503054576000446463831250878020243372848221394266250, ⟨989594943300529119843799200002227996805500191637504000000000000000, 4576668648969304097533403727427281601992871793550129352576860160000, 1023628992135614953474321831396983324673167077013143133176671615582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 33) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (24773/5760)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node117 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (9509/6400) ≤ (450596975427602758858212039918033739875520671534392633251716549647063/165044371576460019106354269318923269913769314614866739200000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(9509/6400))/(9/10) = (1151/1152) by norm_num,
    show ((477/200 : ℝ)+(9509/6400))/(9/10) = (24773/5760) by norm_num]
  linarith only [left117,right117]

private theorem left118 : conjugate Profile.A validA (14369/14400) ≤ (9476382973465403793606749186288238981188813679927762759/3850841751373108095884249450218629010817024000000000000) := by
  rw [conjugate_tail validA (v := (14369/14400)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right118 : conjugate Profile.A validA (61951/14400) ≤ (3196543513179100052021125555577624541710175081668444527/2382872666790083535292209586397736641999677691894531250000) := by
  let k : Knot := ⟨985114241746128276480987690041027740675074252865536000000000000000, 4557394804103968918876977959332642315492752152449456813836861440000, 1023985534838637178825464213238392219541121123916425392531910015582208⟩
  let c : Step := ⟨18974064617220002584836482784081877409914702081554941601738058126948750, ⟨985754341968185539818532191464056348693706529832960000000000000000, 4560148621671219761877135162736678378426069764851949306799718400000, 1023934506369347692038984861614714870402480540713943046688812415582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 27) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (61951/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node118 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (23791/16000) ≤ (11315164542606032892939304003705828194735342296931105738936762894457189/4135992787853212939666645424336833099684397533685828812800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23791/16000))/(9/10) = (14369/14400) by norm_num,
    show ((477/200 : ℝ)+(23791/16000))/(9/10) = (61951/14400) by norm_num]
  linarith only [left118,right118]

private theorem left119 : conjugate Profile.A validA (3583/3600) ≤ (9491048546098182038044850222036329595383186287927762759/3840925880762710364688778837812888230428672000000000000) := by
  rw [conjugate_tail validA (v := (3583/3600)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right119 : conjugate Profile.A validA (15497/3600) ≤ (798713045987591308370123365364758781705866794417599413/600144019450672299163379817402736484297866181030273437500) := by
  let k : Knot := ⟨977433039081441116430453672964684444451486929256448000000000000000, 4524338261458482269514623349817359546073798903915210514282577920000, 1024600334941154249874242266762571457055932110625442305019948415582208⟩
  let c : Step := ⟨19115031303849916093719594415108791660284996529887482641509598518706250, ⟨978073139303498379767998174387713052470119206223872000000000000000, 4527093731947023598339009386649735581989541432414415711245434880000, 1024548927358881612027840622463241229125369311179728136572972415582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (15497/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node119 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5957/4000) ≤ (11416796700666716402973155536759086744966591156500623132213478109099167/4155991645153918880006731241799582157577486538885955584000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5957/4000))/(9/10) = (3583/3600) by norm_num,
    show ((477/200 : ℝ)+(5957/4000))/(9/10) = (15497/3600) by norm_num]
  linarith only [left119,right119]

end SpencerDiscrepancy.WallData.A
