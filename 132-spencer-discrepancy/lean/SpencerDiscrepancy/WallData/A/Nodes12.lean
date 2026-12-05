import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left96 : conjugate Profile.A validA (17/12) ≤ (138939110476912744121495693320577820931491736782897309/107198601193488985896979593575576004198400000000000000) := by
  rw [conjugate_tail validA (v := (17/12)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right96 : conjugate Profile.A validA (233/60) ≤ (50004412174886686885279623045236447283395497914584516/10487759978959194349875622862851220143697041351318359375) := by
  let k : Knot := ⟨3349004361803601782032831445285677153484073093562368000000000000000, 14140105482397552552601446316777617627873696376759772397667614720000, 924322843475523538180765851014329777141288077887378646713183615582208⟩
  let c : Step := ⟨6012772548819582659858124044324965982681548985225758611965361654898125, ⟨3351564762691830835383009450977791585558602201432064000000000000000, 14150048555841934048877507089414907796741252239852762657519042560000, 924258160955348361593206856513364080456954258451011546884550015582208⟩⟩
  have hm : InCell k c Cells.A.Block018.start Cells.A.Block018.steps := mem_of_lookup (i := 4) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift18 hm) (v := (233/60)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node96 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/100) ≤ (468773093143788524326440835754033095975665160080846346205392265773/324321020049077192528811229417746363582301534578278400000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/100))/(9/10) = (17/12) by norm_num,
    show ((477/200 : ℝ)+(111/100))/(9/10) = (233/60) by norm_num]
  linarith only [left96,right96]

private theorem left97 : conjugate Profile.A validA (1201/900) ≤ (7555192958571453772215513503288368521726002031927762759/5149820801335210882490899675370671241691136000000000000) := by
  rw [conjugate_tail validA (v := (1201/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right97 : conjugate Profile.A validA (3569/900) ≤ (206234301233911547626554122948676809032596509092169531/55217540682235106571799760143211068575004905761718750000) := by
  let k : Knot := ⟨2652575320205299270784413897030551629212155753005056000000000000000, 11407889314511294187868021831175405517996078529668292054079242240000, 943901456068164610315884511796661163071455417467361807228153215582208⟩
  let c : Step := ⟨7474558079278596563437217210922598465339411065424991053442371232821250, ⟨2655135721093528324134591902722666061286684860874752000000000000000, 11418042920687687110083502959933910500066252372252339977930670080000, 943821048361098028920363665587924051285638840645122426644934015582208⟩⟩
  have hm : InCell k c Cells.A.Block015.start Cells.A.Block015.steps := mem_of_lookup (i := 116) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift15 hm) (v := (3569/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node97 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (148/125) ≤ (209463141995056817586496468067100907133762019120568659396966938474563/128171787842832715080744538255451421732803759101496524800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(148/125))/(9/10) = (1201/900) by norm_num,
    show ((477/200 : ℝ)+(148/125))/(9/10) = (3569/900) by norm_num]
  linarith only [left97,right97]

private theorem left98 : conjugate Profile.A validA (1127/900) ≤ (163765128220823624372137686678107513794814805876076791/98622713098009867025221226089529923862528000000000000) := by
  rw [conjugate_tail validA (v := (1127/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right98 : conjugate Profile.A validA (3643/900) ≤ (3417486927535734809720427147949193673101941272703600777/1171123404378134881299576401943008272653356575195312500000) := by
  let k : Knot := ⟨2094407926571365640445608656149605436964810237411328000000000000000, 9172242223864855460047428227485712789346639074032940974467973120000, 963439840641663225232825524421112096030721463839427674483142015582208⟩
  let c : Step := ⟨9325286851916763945232616193991093870558158187439106646145378910047500, ⟨2095688127015480167120697658995662653002074791346176000000000000000, 9177424200584869774779272962793936919360641597486170184393687040000, 963389682162355968638826372474567438671898879600455665140575615582208⟩⟩
  have hm : InCell k c Cells.A.Block012.start Cells.A.Block012.steps := mem_of_lookup (i := 100) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift12 hm) (v := (3643/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node98 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (629/500) ≤ (48110225237445626390395391853644252717605277510681778566201850900329/26029922533163610356507854584367606927226221261592985600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/500))/(9/10) = (1127/900) by norm_num,
    show ((477/200 : ℝ)+(629/500))/(9/10) = (3643/900) by norm_num]
  linarith only [left98,right98]

private theorem left99 : conjugate Profile.A validA (109/90) ≤ (8259140444944809505244363219196718003055887215927762759/4673859012036119785108310279895113783050240000000000000) := by
  rw [conjugate_tail validA (v := (109/90)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right99 : conjugate Profile.A validA (184/45) ≤ (3377759365938005854744579726223543806226513473392663277/1310717661938914888569557219438052570802345083984375000000) := by
  let k : Knot := ⟨1857570844410178205554143129629020470070867759464448000000000000000, 8208760519913257925196060070474054685362915585134903410210897920000, 973253619872580914460491404197491003234097821463895498690604415582208⟩
  let c : Step := ⟨10436831963019598791103120416157675792328059194099377336935623258345000, ⟨1858851044854292732229232132475077686108132313399296000000000000000, 8213995266516728235739397837522930168140950098464655628136611840000, 973197482658963423329202179813596078160257754656484984701791615582208⟩⟩
  have hm : InCell k c Cells.A.Block011.start Cells.A.Block011.steps := mem_of_lookup (i := 43) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift11 hm) (v := (184/45)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node99 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/200) ≤ (271473631741439724667057327009625200636938960078220370975500330032307/138063229799079903790179789039801894875595637002967449600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/200))/(9/10) = (109/90) by norm_num,
    show ((477/200 : ℝ)+(259/200))/(9/10) = (184/45) by norm_num]
  linarith only [left99,right99]

private theorem left100 : conjugate Profile.A validA (117/100) ≤ (104861600087274832299431849273656392965010480789231639/55743272620614272666429388659299522183168000000000000) := by
  rw [conjugate_tail validA (v := (117/100)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right100 : conjugate Profile.A validA (413/100) ≤ (20598473306984666445211284828438378249186427666074021/9056157110030653257215250739628585046292878051757812500) := by
  let k : Knot := ⟨1647617971575395830839546662875637039959480914149376000000000000000, 7346023133821622568107497650538955811413361093318000086393815040000, 982991267682943146566804759155747397894825003866944024272121215582208⟩
  let c : Step := ⟨11682034981828914865635499696531275757159675634459334580709169059894375, ⟨1648898172019510357514635665721694255996745468084224000000000000000, 7351310238882481779161613991351528348325109118041278064319528960000, 982928432821216370441959344669456611083273039663578466776722815582208⟩⟩
  have hm : InCell k c Cells.A.Block010.start Cells.A.Block010.steps := mem_of_lookup (i := 7) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift10 hm) (v := (413/100)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node100 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/250) ≤ (634899105430157245063134342307043418090822619264775099248781656247/303388009197152328518591948081327754892543946706124800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/250))/(9/10) = (117/100) by norm_num,
    show ((477/200 : ℝ)+(333/250))/(9/10) = (413/100) by norm_num]
  linarith only [left100,right100]

private theorem left101 : conjugate Profile.A validA (254/225) ≤ (8728438769193713327263596363135617657275810671927762759/4356551152503392386853250682911408810622976000000000000) := by
  rw [conjugate_tail validA (v := (254/225)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right101 : conjugate Profile.A validA (1877/450) ≤ (35865229192760011184419457376899949332663413170568181/17874671511766132706533140638612323184926610412597656250) := by
  let k : Knot := ⟨1459428506290560409601463244505226282481591485726720000000000000000, 6565002207935939305676648952501709837032617462701247859313868800000, 992768129306964335445186594169900058937677686587089135158111615582208⟩
  let c : Step := ⟨13094394964632529840091037844040181686888154803359923907849187566915625, ⟨1460708706734674936276552247351283498518856039661568000000000000000, 6570341879957863301511348857719621241457349516090398221239582720000, 992697697699947381867712585704438114460907160862781813113695615582208⟩⟩
  have hm : InCell k c Cells.A.Block008.start Cells.A.Block008.steps := mem_of_lookup (i := 116) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift8 hm) (v := (1877/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node101 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1369/1000) ≤ (625720092710382719288275657483493183064726325954081516681072788470989/280798083514421545974318350842811827061778586244481024000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1369/1000))/(9/10) = (254/225) by norm_num,
    show ((477/200 : ℝ)+(1369/1000))/(9/10) = (1877/450) by norm_num]
  linarith only [left101,right101]

private theorem left102 : conjugate Profile.A validA (133/120) ≤ (421226826202663775369924030910492503372894835044179179/203677342267629073204261227793594407976960000000000000) := by
  rw [conjugate_tail validA (v := (133/120)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right102 : conjugate Profile.A validA (503/120) ≤ (182407105673697924192283521500825193229897178643884939/96808466856568858402341178769993861460433818969726562500) := by
  let k : Knot := ⟨1372374876090772595695411050973335591947601818157056000000000000000, 6200998492059633444593150239092451502582783340379374736365322240000, 997699548736223249360413948342996824006224859501130016808185215582208⟩
  let c : Step := ⟨13875396013454867135280737598398431501060615044529638495847611017821875, ⟨1373655076534887122370500053819392807984866372091904000000000000000, 6206364677705215783218199981227747200498068995752561962291036160000, 997624916312055212765341731049243985879133509478714570890489215582208⟩⟩
  have hm : InCell k c Cells.A.Block008.start Cells.A.Block008.steps := mem_of_lookup (i := 48) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift8 hm) (v := (503/120)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node102 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/80) ≤ (16352930936163071651414794598523854466577289293923517444275451925561/7109995305035160200332883952335744712695738662649856000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/80))/(9/10) = (133/120) by norm_num,
    show ((477/200 : ℝ)+(111/80))/(9/10) = (503/120) by norm_num]
  linarith only [left102,right102]

private theorem left103 : conjugate Profile.A validA (979/900) ≤ (8963087931318165238273212935105067484385772399927762759/4197897222737028687725720884419556324409344000000000000) := by
  rw [conjugate_tail validA (v := (979/900)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right103 : conjugate Profile.A validA (3791/900) ≤ (3267059343892665467908572558081250044261649322295007027/1846652926426712006139364323819553877929124491699218750000) := by
  let k : Knot := ⟨1290442047667442888489714868825673765562670366326784000000000000000, 5856711376123760005782499522308439957221325004786490901119631360000, 1002618068943203924435492346531922819833858830446983735808044415582208⟩
  let c : Step := ⟨14704315694215618321549513512104920023459683782959893364479320196421250, ⟨1291722248111557415164803871671730981599934920261632000000000000000, 5862104005318012325737920497153347064834646849808066223045345280000, 1002538977959067164747123069494744823156151622344992657012370815582208⟩⟩
  have hm : InCell k c Cells.A.Block007.start Cells.A.Block007.steps := mem_of_lookup (i := 112) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift7 hm) (v := (3791/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node103 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (703/500) ≤ (8296279973205708063521904863807781819074880468020751376580281874129459/3494140350128121753372761751718989368587907556258506342400000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/500))/(9/10) = (979/900) by norm_num,
    show ((477/200 : ℝ)+(703/500))/(9/10) = (3791/900) by norm_num]
  linarith only [left103,right103]

end SpencerDiscrepancy.WallData.A
