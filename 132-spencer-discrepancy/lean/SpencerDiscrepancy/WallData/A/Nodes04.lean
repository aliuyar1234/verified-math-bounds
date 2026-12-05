import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left32 : conjugate Profile.A validA (22/9) ≤ (7206227527086747614437251931109514106539039823950475777/36227614320282296572579123498837194560896737304687500000) := by
  let k : Knot := ⟨103481162298665420200794278052496886724168423661633536000000000000000, 300297848804050998955246304014131631373222897634634357259307581440000, 581858168167298725643473877929365601345762106891373430313004415582208⟩
  let c : Step := ⟨288469083816686965210168071575242241818808291168863412226529182592500, ⟨103563095127088749907999974234644548550553355113463808000000000000000, 300498130937826495323668073722242814390874749504170360966553272320000, 581758865386454035174315767104448596322485666105012390544223615582208⟩⟩
  have hm : InCell k c Cells.A.Block056.start Cells.A.Block056.steps := mem_of_lookup (i := 95) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift56 hm) (v := (22/9)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right32 : conjugate Profile.A validA (257/90) ≤ (2794716416031896740346396932989656081547068397177776951/36347976358543871646553129029049674078648689575195312500) := by
  let k : Knot := ⟨44489525833868031012693026906180371727017778343837696000000000000000, 145342398947501400683122218484379891516524095721264095082410147840000, 679746403352619255721264333344834691441203657954371120061689215582208⟩
  let c : Step := ⟨578854977644470185738485699381810359988291774285379261255550593309375, ⟨44530492248079695866295874997254202640210244069752832000000000000000, 145459388540158681653805950767760926272260453142412440232032993280000, 679646770649826025078325410634125761984547058505759281306873215582208⟩⟩
  have hm : InCell k c Cells.A.Block047.start Cells.A.Block047.steps := mem_of_lookup (i := 70) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift47 hm) (v := (257/90)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node32 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/200) ≤ (23952101865646008476865865183134985030990420500403168164020085317/78160430454199729930276262100935637796212115668822540527343750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/200))/(9/10) = (22/9) by norm_num,
    show ((477/200 : ℝ)+(37/200))/(9/10) = (257/90) by norm_num]
  linarith only [left32,right32]

private theorem left33 : conjugate Profile.A validA (4363/1800) ≤ (914228743153760692152981689604251512384804509480088769/4394646134979238991820891972699485630558034027099609375) := by
  let k : Knot := ⟨107577803719831905561079087159879978043414996253147136000000000000000, 310270496362580658939427189283175224766317666100436229661592125440000, 576965863320226300246608494397047073263926267929672927914438015582208⟩
  let c : Step := ⟨279945465477976758030258067310322538702757496410896668863697257023125, ⟨107659736548255235268284783342027639869799927704977408000000000000000, 310469094871255952819391007393614551845309877572342482072837816320000, 576869494715178523241600773796736898519881163601732998821522815582208⟩⟩
  have hm : InCell k c Cells.A.Block057.start Cells.A.Block057.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift57 hm) (v := (4363/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right33 : conjugate Profile.A validA (5177/1800) ≤ (5527187972971598383047722723044169979645055749600475777/75582446334186993470948309932304739748122987304687500000) := by
  let k : Knot := ⟨42523137951708118039756318534636487893779423499911168000000000000000, 139706467589124551557782776735709882971077121974256534492513566720000, 684624316813063436218127955296308985082763337570280733544492415582208⟩
  let c : Step := ⟨601839217285697744190723726540035187728602379247399808068118568192500, ⟨42564104365919782893359166625710318806971889225826304000000000000000, 139824296429338836499952282667802220612836073480567723802136412160000, 684520728055635551797014217470492783045908515124193334897094015582208⟩⟩
  have hm : InCell k c Cells.A.Block047.start Cells.A.Block047.steps := mem_of_lookup (i := 22) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift47 hm) (v := (5177/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node33 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/2000) ≤ (14782047395482328480834132643260704681100525098387049330256599033/47317639015788813221262327402330624009223365000124218105468750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/2000))/(9/10) = (4363/1800) by norm_num,
    show ((477/200 : ℝ)+(407/2000))/(9/10) = (5177/1800) by norm_num]
  linarith only [left33,right33]

private theorem left34 : conjugate Profile.A validA (721/300) ≤ (824772011311756146986139231019256762193998867563160503/3791903130765371673388674489858341896811904785156250000) := by
  let k : Knot := ⟨111838310797845050335775288631558393015431431748321280000000000000000, 320554063965122376125714810769331787837734093920530804518368051200000, 572027646097124769666030299556162230150543297435042518850809215582208⟩
  let c : Step := ⟨271743574154427267169455186392381323655538676850192116591216246433750, ⟨111920243626268380042980984813706054841816363200151552000000000000000, 320750963024729363004496624538991730247226686881079580065613742080000, 571934100916361627522671222398726532958129900149512937961106815582208⟩⟩
  have hm : InCell k c Cells.A.Block057.start Cells.A.Block057.steps := mem_of_lookup (i := 69) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift57 hm) (v := (721/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right34 : conjugate Profile.A validA (869/300) ≤ (151820771977937311551817848926206291489780342296747157/2183365591699318813940615500851712454610159118652343750) := by
  let k : Knot := ⟨40638682897971534774025306345240265886926000107814912000000000000000, 134266813337296586898253038975382968510025759987526700745862676480000, 689485051902538214416705800520018371118736100181753073111084415582208⟩
  let c : Step := ⟨625876293896159539102159318582996742242225470496699061522327655055625, ⟨40659166105077367200826730390777181343522232970772480000000000000000, 134326148212740960457236736175668233526767350295235336296674099200000, 689431188889190003604935072967660744065313499274134017570450815582208⟩⟩
  have hm : InCell k c Cells.A.Block046.start Cells.A.Block046.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift46 hm) (v := (869/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node34 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/500) ≤ (8463505502245149428820538037635286169408337712362110762541182559/26536547923475480059286536826246296149804394613838165087890625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/500))/(9/10) = (721/300) by norm_num,
    show ((477/200 : ℝ)+(111/500))/(9/10) = (869/300) by norm_num]
  linarith only [left34,right34]

private theorem left35 : conjugate Profile.A validA (4289/1800) ≤ (942257852759855813047270531744113765906380014921495019/4144433111082661594515428599867155189622048187255859375) := by
  let k : Knot := ⟨116180750704281524817677186285384469813832798695325696000000000000000, 330945764984329531904027794133231911599792445309946767018389667840000, 567139904035231745268623905016311357844935138571493626692447615582208⟩
  let c : Step := ⟨264006525392255751544331479333842069164331103538973586813206871453125, ⟨116262683532704854524882882467532131640217730147155968000000000000000, 331140981942927505115247966033923602876318583300373040421635358720000, 567049022261054325284771231026186255413193289775997288792927615582208⟩⟩
  have hm : InCell k c Cells.A.Block057.start Cells.A.Block057.steps := mem_of_lookup (i := 122) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift57 hm) (v := (4289/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right35 : conjugate Profile.A validA (5251/1800) ≤ (5406593722206253437249731601825211859293576979121569527/81790209037140296118471048733133925111062348144531250000) := by
  let k : Knot := ⟨38815677465552448788698566292454790249861275304591360000000000000000, 128967197452155482046662921158063405287603874336310736531646054400000, 694375766485446385528190963581200156578744318446067295588396415582208⟩
  let c : Step := ⟨651269676703771438641422124505584734867125628117410510681101181908750, ⟨38836160672658281215499990337991705706457508167548928000000000000000, 129026953129238184620011744999404619332106802843707195442457477120000, 694319718113536967483150103282941043597278290621030896268946815582208⟩⟩
  have hm : InCell k c Cells.A.Block046.start Cells.A.Block046.steps := mem_of_lookup (i := 7) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift46 hm) (v := (5251/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node35 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/2000) ≤ (26242018244620236472194606060316570497030700861500944045932143401/80481009314649076233711166054094775165759782572595496826171875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/2000))/(9/10) = (4289/1800) by norm_num,
    show ((477/200 : ℝ)+(481/2000))/(9/10) = (5251/1800) by norm_num]
  linarith only [left35,right35]

private theorem left36 : conjugate Profile.A validA (1063/450) ≤ (3829622697723993441550954305211031612464006515712151951/16119143717074142214979890891479864420595132934570312500) := by
  let k : Knot := ⟨120605123439141329006784780121358208438619097094160384000000000000000, 341443128482473327081000209578260241649028574155682694313656975360000, 562299769468570535661805656246019206635504410114509047310790015582208⟩
  let c : Step := ⟨256703330164946427348024250139531099082408830752035245843656121279375, ⟨120687056267564658713990476303505870265004028545990656000000000000000, 341636679702790545502211703174663317904888112472886569764902666240000, 562211401750962118221583692197945263060103427546420884567698815582208⟩⟩
  have hm : InCell k c Cells.A.Block058.start Cells.A.Block058.steps := mem_of_lookup (i := 48) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift58 hm) (v := (1063/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right36 : conjugate Profile.A validA (661/225) ≤ (2673791610280664701216266906975660233444005590323089451/42558929144691530847359581145915561435648749145507812500) := by
  let k : Knot := ⟨37074604861556692510577522421816976439181481953198080000000000000000, 123870099658356596525394972602753284755908957071826814168675123200000, 699236503094458307985499114040935615584822890906310401829318015582208⟩
  let c : Step := ⟨677766699736290959774401295313599733356361740973096181735340346924375, ⟨37095088068662524937378946467353891895777714816155648000000000000000, 123930273553081455585012444852917195268407254152849493623486545920000, 699178174384534481553807297199059536985450890308445486321708415582208⟩⟩
  have hm : InCell k c Cells.A.Block045.start Cells.A.Block045.steps := mem_of_lookup (i := 50) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift45 hm) (v := (661/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node36 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/1000) ≤ (20387300566982766815607247425200008053270943513476903559433680583/61078855180841600024998066144969101058746120116080907464599609375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/1000))/(9/10) = (1063/450) by norm_num,
    show ((477/200 : ℝ)+(259/1000))/(9/10) = (661/225) by norm_num]
  linarith only [left36,right36]

private theorem left37 : conjugate Profile.A validA (281/120) ≤ (864758428078046881156172659392192055533197669370973003/3484101278692258069222346930288859023717339355468750000) := by
  let k : Knot := ⟨125193361830847792610303766321627270716175258396655616000000000000000, 352235581682613656322360955170855461363608267713204826015415664640000, 557418476716492457925444291217741968294181003320941588385836415582208⟩
  let c : Step := ⟨249685211235009187834269934110640636436236109637471238134542694821250, ⟨125275294659271122317509462503774932542560189848485888000000000000000, 352427452979439199522211763177462815202978215767213331994661355520000, 557332524920607161432296356559410439906927354717271884802502015582208⟩⟩
  have hm : InCell k c Cells.A.Block058.start Cells.A.Block058.steps := mem_of_lookup (i := 104) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift58 hm) (v := (281/120)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right37 : conjugate Profile.A validA (71/24) ≤ (587855966599093074877947074347501992524097290345191753/9847418916321837083178245676871863718903327148437500000) := by
  let k : Knot := ⟨35394981878878433512860750687789908998290387190677504000000000000000, 118918527043498276898750713355659877115424848110780739578138460160000, 704117777201997667552649817045678011271254453027753298576223615582208⟩
  let c : Step := ⟨705707060606552135536840949283063520587436422012912030894301655022500, ⟨35415465085984265939662174733326824454886620053635072000000000000000, 118979120917980747268996250142002125978791449768654109080949882880000, 704057043940175669380104931212221000321882780071413092113657215582208⟩⟩
  have hm : InCell k c Cells.A.Block044.start Cells.A.Block044.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift44 hm) (v := (71/24)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node37 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/400) ≤ (37621655883447861074641457549275897672324292507115475807006547/109969921312097894576139375384028173210064275519533149218750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/400))/(9/10) = (281/120) by norm_num,
    show ((477/200 : ℝ)+(111/400))/(9/10) = (71/24) by norm_num]
  linarith only [left37,right37]

private theorem left38 : conjugate Profile.A validA (2089/900) ≤ (988659502633693662164969006939124770770775384001182519/3813931855493347978870061308129827184770137054443359375) := by
  let k : Knot := ⟨129945465879400915628234144886191656646501282602811392000000000000000, 363315652032099984737613489832802325244844276256058009483665735680000, 552500182091689848460858200068468548331165485051907591560441215582208⟩
  let c : Step := ⟨242953106073559399205405993085794764170831335090545944339890050433125, ⟨130027398707824245335439841068339318472886214054641664000000000000000, 363505830650939110488720989724491924649727758616705142278911426560000, 552416547759966138445715591033479123624423936369818832605228415582208⟩⟩
  have hm : InCell k c Cells.A.Block059.start Cells.A.Block059.steps := mem_of_lookup (i := 34) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift59 hm) (v := (2089/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right38 : conjugate Profile.A validA (2681/900) ≤ (5235732945048760484379742441902838745124482068556725777/92325076050513295671824304168436175791871663085937500000) := by
  let k : Knot := ⟨33776808517517671795548251090373587927187991017029632000000000000000, 114114868510127229463852045347432294029705376411033696248036065280000, 709015572846181491851228421049083422158142148841939744146271615582208⟩
  let c : Step := ⟨735155505028297606511245874413689731335509943255112580238399263422500, ⟨33797291724623504222349675135910503383784223879987200000000000000000, 114175883780628683163694696735917063373210710591660294550847488000000, 708952305246551141270740510013603398751208100412810207616249215582208⟩⟩
  have hm : InCell k c Cells.A.Block044.start Cells.A.Block044.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift44 hm) (v := (2681/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node38 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/125) ≤ (88042669982786533008444838826018889855214533740519132186959660733/250807673260861890194422730508135356864615264199191583105468750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/125))/(9/10) = (2089/900) by norm_num,
    show ((477/200 : ℝ)+(37/125))/(9/10) = (2681/900) by norm_num]
  linarith only [left38,right38]

private theorem left39 : conjugate Profile.A validA (4141/1800) ≤ (8042588297971254354788692658357132869142562734004382027/29714836699021009718642732735901299927806267089843750000) := by
  let k : Knot := ⟨134779502756377368353370219632903704403212238260797440000000000000000, 374487363552223072570021428658232057408291934740853900787161497600000, 547629898989509287635896063595961765696566155179399338922028415582208⟩
  let c : Step := ⟨236609886661238567493597834658616491920253053536172726266613730756250, ⟨134861435584800698060575915815051366229597169712627712000000000000000, 374675865997551063101823175476752627043465691630358719598407188480000, 547548448251669599393581940319248919606944794522275656634412415582208⟩⟩
  have hm : InCell k c Cells.A.Block059.start Cells.A.Block059.steps := mem_of_lookup (i := 93) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift59 hm) (v := (4141/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right39 : conjugate Profile.A validA (5399/1800) ≤ (21774874929140211311175614599606287912224085330662779/404287660723729462529522119349692188818165405273437500) := by
  let k : Knot := ⟨32220084777474407358640023629568013225874293432254464000000000000000, 109461555947376059038995303199233758677105999087646645458367938560000, 713925143769981022556987481780909498463776380204880872057286015582208⟩
  let c : Step := ⟨766173246557207369246706688715980990512581056739512683586648563741875, ⟨32240567984580239785441447675104928682470526295212032000000000000000, 109522993621467549141843383148169557976696350589163808369179361280000, 713859206778583805966625562662956009639520770463729756331257215582208⟩⟩
  have hm : InCell k c Cells.A.Block043.start Cells.A.Block043.steps := mem_of_lookup (i := 69) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift43 hm) (v := (5399/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node39 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (629/2000) ≤ (771346474912930182460037105834805380892168640981614801080438891/2139203295931053218713322422787000478041504931449496826171875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/2000))/(9/10) = (4141/1800) by norm_num,
    show ((477/200 : ℝ)+(629/2000))/(9/10) = (5399/1800) by norm_num]
  linarith only [left39,right39]

end SpencerDiscrepancy.WallData.A
