import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left40 : conjugate Profile.B validB (4067/1800) ≤ (65310041087853964281986778117461883703926232338839593/221456726544121300556233330496728161406583672314453125) := by
  let k : Knot := ⟨455014587792969972921857797679809193249313109321973760000000000000000, 1250784429568015712325301192109649285515494646523893499031453696000000, 1706348110459001738004208935614721462418973805078007087570032539992064⟩
  let c : Step := ⟨725681391705394238670712714348529735847677432335879264451720452809195, ⟨455402825495864998496023205357010395632631635865763840000000000000000, 1251661592819358077716637034321476803400796581703653307935883264000000, 1705975026771796470424660286331028083142895556990208259238860699992064⟩⟩
  have hm : InCell k c Cells.B.Block040.start Cells.B.Block040.steps := mem_of_lookup (i := 52) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift40 hm) (v := (4067/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right40 : conjugate Profile.B validB (5473/1800) ≤ (20265453839859534700337733796987826084341127470005734/405974751569819354521615979024192618842733837841796875) := by
  let k : Knot := ⟨93613816110563041570633926165139924677679712871383040000000000000000, 322333961159175364494457508834033715372035181020078718880579584000000, 2296200915665831868984715838485756665122194072253015306099169179992064⟩
  let c : Step := ⟨2660640092661558808067636734191184774105372021988816264240964256705290, ⟨93662345823424919767404602124790074975594528689356800000000000000000, 322481519581203312458844678068428915543258043652700904913633280000000, 2296029931293860518539127974809745103207442179205071037031454619992064⟩⟩
  have hm : InCell k c Cells.B.Block022.start Cells.B.Block022.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift22 hm) (v := (5473/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node40 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (703/2000) ≤ (1584274142996275873326767210910527173464580174160998221706557334/4134937488769218476544835214302241255172663849284409067587890625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/2000))/(9/10) = (4067/1800) by norm_num,
    show ((477/200 : ℝ)+(703/2000))/(9/10) = (5473/1800) by norm_num]
  linarith only [left40,right40]

private theorem left41 : conjugate Profile.B validB (403/180) ≤ (33225608355713862991777661073239681963337122738833859/108043204948540452117228566993443507417821817675781250) := by
  let k : Knot := ⟨471320571314561047036804920122259693348691224161157120000000000000000, 1287461484104404595943456311068287857395270944348342412537495552000000, 1690866481654672603094775626471444930633468524676094657250662299992064⟩
  let c : Step := ⟨708083647355341787719049578956783211750618520234540907045773741270460, ⟨471708809017456072610970327799460895732009750704947200000000000000000, 1288330690343853173622221962252837796867438358863686948481925120000000, 1690502445231767697525363568588695025581116398982664288662394779992064⟩⟩
  have hm : InCell k c Cells.B.Block040.start Cells.B.Block040.steps := mem_of_lookup (i := 94) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift40 hm) (v := (403/180)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right41 : conjugate Profile.B validB (551/180) ≤ (3088477328245475367956993912499690372135327798143911/65119047526095785351050792455360362790254279443359375) := by
  let k : Knot := ⟨89294671665855882058043765756276548163261105071718400000000000000000, 309156639440404215191137520314190749173956813066723459218800640000000, 2311741460727209834940194259123599500173027807382281238918666139992064⟩
  let c : Step := ⟨2774013068129030734700322643612795579077445440471450196210464804650445, ⟨89343201378717760254814441715926698461175920889692160000000000000000, 309305196331733615082413857973313534591345675201575149251854336000000, 2311563190511857301244094670215022688861315772357175869245429659992064⟩⟩
  have hm : InCell k c Cells.B.Block022.start Cells.B.Block022.steps := mem_of_lookup (i := 24) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift22 hm) (v := (551/180)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node41 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/100) ≤ (191426505892948766345119994137057258583009902040707573340332571/485375448281525480493198786687248605288016294351941960810546875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/100))/(9/10) = (403/180) by norm_num,
    show ((477/200 : ℝ)+(37/100))/(9/10) = (551/180) by norm_num]
  linarith only [left41,right41]

private theorem left42 : conjugate Profile.B validB (1331/600) ≤ (7515656123601485157393008961485832423398094813794677/23443748898007147266762943702362253472813594384765625) := by
  let k : Knot := ⟨488014792539047146725917450241911395831387865544130560000000000000000, 1324669687819497202418234531071418042674305858476482229987966976000000, 1675395447642714654167910230818279589795107234710099223111997339992064⟩
  let c : Step := ⟨691395711176889379703376078644423059188381171026767744501692126623535, ⟨488403030241942172300082857919112598214706392087920640000000000000000, 1325530942373756026855419423475437379088996264644020988012396544000000, 1675039990738083838203535896965022861395698957725391997972715419992064⟩⟩
  have hm : InCell k c Cells.B.Block041.start Cells.B.Block041.steps := mem_of_lookup (i := 9) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift41 hm) (v := (1331/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right42 : conjugate Profile.B validB (1849/600) ≤ (245498663203577911544484272867669907928543180892239/5449062744289805540678940379147087036636562792968750) := by
  let k : Knot := ⟨85169646072596235332536309186013772840501760543948800000000000000000, 296486843630107921365515901336193411866361933308377872969236480000000, 2327217300255216000035710364023546132069863379176849169296332699992064⟩
  let c : Step := ⟨2892636979651661713664370140931420684821212602163452139768103279937060, ⟨85218175785458113529306985145663923138416576361922560000000000000000, 296636394821635182328172417842537417818026305455256115322290176000000, 2327031406748359882229942513540581130128146709978789827853096859992064⟩⟩
  have hm : InCell k c Cells.B.Block021.start Cells.B.Block021.steps := mem_of_lookup (i := 67) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift21 hm) (v := (1849/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node42 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (777/2000) ≤ (290009690999984870159865702090202324363799990912307734209871053/713848736613259577042806492515638293541793937645212273310546875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/2000))/(9/10) = (1331/600) by norm_num,
    show ((477/200 : ℝ)+(777/2000))/(9/10) = (1849/600) by norm_num]
  linarith only [left42,right42]

private theorem left43 : conjugate Profile.B validB (989/450) ≤ (68882419281968716110659943403031374868374529234152093/206169941630296289633284885706369894770562565087890625) := by
  let k : Knot := ⟨505097251466428271989195388038764300697403033470894080000000000000000, 1362393338864705497304706459491897805276276863529791617622867968000000, 1659932376306891894706661118995290216024875865965186477818582939992064⟩
  let c : Step := ⟨675588827238830564567527586283634953750432774378125954405046820159215, ⟨505485489169323297563360795715965503080721560014684160000000000000000, 1363246645711068470634594423203034797674336295559820241887297536000000, 1659585045958364409049849242672142927953507837794951170112296859992064⟩⟩
  have hm : InCell k c Cells.B.Block041.start Cells.B.Block041.steps := mem_of_lookup (i := 53) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift41 hm) (v := (989/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right43 : conjugate Profile.B validB (698/225) ≤ (39409903757157979221216963518916207767950937264620843/921031183159108847876651541785403706067946246826171875) := by
  let k : Knot := ⟨81190209617922223197340880494701448411486863470100480000000000000000, 284182414806146937173761935877912330287119443605106888338833408000000, 2342790044304500999134694830675612763412269976371317223115397019992064⟩
  let c : Step := ⟨3018084847677029781326011382149164650696781971834268983832705769562925, ⟨81238739330784101394111556454351598709401679288074240000000000000000, 284332966511289366346385865515134409793581069571834899651887104000000, 2342596088968843374627529679802211393356544952355659852519249819992064⟩⟩
  have hm : InCell k c Cells.B.Block020.start Cells.B.Block020.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift20 hm) (v := (698/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node43 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/1000) ≤ (3657273006722720443117738137427447069494690600485885665759025132/8733347272038884024713206864313724239450567120355242896533203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/1000))/(9/10) = (989/450) by norm_num,
    show ((477/200 : ℝ)+(407/1000))/(9/10) = (698/225) by norm_num]
  linarith only [left43,right43]

private theorem left44 : conjugate Profile.B validB (3919/1800) ≤ (35089719729195811200615422195750917162660358334771359/100803580437547038324548759687367426452066581933593750) := by
  let k : Knot := ⟨522567948096704422826638733512818407946736727941447680000000000000000, 1400616680227384321531655517444987705615303129093880016722198528000000, 1644473886356216032367128362915242579349678262394503320834611099992064⟩
  let c : Step := ⟨660637260220964213691530838955379837760782214800250808645100345186580, ⟨522956185799599448400804141190019610330055254485237760000000000000000, 1401462041608174042077208393371617887498900001740208529626628096000000, 1644134242832535210034868737918317944592932252059285436806666139992064⟩⟩
  have hm : InCell k c Cells.B.Block041.start Cells.B.Block041.steps := mem_of_lookup (i := 98) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift41 hm) (v := (3919/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right44 : conjugate Profile.B validB (5621/1800) ≤ (19522144085034740522027112010185357635480857453052609/480484146512532055014304101873298463804950153710937500) := by
  let k : Knot := ⟨77404892014695723849228155641989725174131229668147200000000000000000, 272400433042082762960392654536718738814714910407194827680645120000000, 2358245721810849127661296882065568735473812218537746584939468699992064⟩
  let c : Step := ⟨3148952931570808349068499542661268899832337616936080730974394690827080, ⟨77453421727557602045998831601639875472046045486120960000000000000000, 272551977726439673685149061971400482469292437658096581073698816000000, 2358043356319606240358536177138327356405188784365370791411783579992064⟩⟩
  have hm : InCell k c Cells.B.Block020.start Cells.B.Block020.steps := mem_of_lookup (i := 35) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift20 hm) (v := (5621/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node44 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (851/2000) ≤ (34362415331677283579077797233185552689887312751455667107615209/79556933866284773104914685986780298868434325964171652910156250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/2000))/(9/10) = (3919/1800) by norm_num,
    show ((477/200 : ℝ)+(851/2000))/(9/10) = (5621/1800) by norm_num]
  linarith only [left44,right44]

private theorem left45 : conjugate Profile.B validB (647/300) ≤ (441379653876431920834556618367690069623050878314114/1217337454016296379240455912651436044062985302734375) := by
  let k : Knot := ⟨540815120132770624812412894341274919962707475499581440000000000000000, 1440161291666365141282485951519043922203746426274902198110388224000000, 1628683443667290149160432553373976255050005009661297566138439579992064⟩
  let c : Step := ⟨646224039151064669689721737166812360305841798732913491709084581147890, ⟨541203357835665650386578302018476122346026002043371520000000000000000, 1440998536848554018177309733546224391684670145799453620454817792000000, 1628351210196730057555052934808164343601491080230375146446591899992064⟩⟩
  have hm : InCell k c Cells.B.Block042.start Cells.B.Block042.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift42 hm) (v := (647/300)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right45 : conjugate Profile.B validB (943/300) ≤ (2149565118601745354918734408780624651974234996467651/55727569250137972258614110766290798271726113378906250) := by
  let k : Knot := ⟨73765163550054859091427458668228452830520043320115200000000000000000, 260996985082906907618159265895761849398061608301630538561617920000000, 2373755093792397279861803154856380654990950842845188651477309339992064⟩
  let c : Step := ⟨3287000090427836726408241176156048673468543565172680243521726503136780, ⟨73813693262916737288198134627878603128434859138088960000000000000000, 261149526182295709541865294844150711240138705327763923314671616000000, 2373543856786805382585228218794127762715099950261104949670123419992064⟩⟩
  have hm : InCell k c Cells.B.Block019.start Cells.B.Block019.steps := mem_of_lookup (i := 88) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift19 hm) (v := (943/300)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node45 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/250) ≤ (8893030608337048077964062072046007031512992100817428347017091/19951925245193770697046721556647222227943650742069388408203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/250))/(9/10) = (647/300) by norm_num,
    show ((477/200 : ℝ)+(111/250))/(9/10) = (943/300) by norm_num]
  linarith only [left45,right45]

private theorem left46 : conjugate Profile.B validB (769/360) ≤ (72925802838392493890725411204992565401865222915402093/193155591965274783697603487660582241852292554931640625) := by
  let k : Knot := ⟨559062292168836826798187055169731431978678223057715200000000000000000, 1479328451136497146736626956699195984266911681261962436458577920000000, 1613227706152283000740074906451697654034303282750522048091985819992064⟩
  let c : Step := ⟨632942701630305256484191045437752727534219514185882203960711464341375, ⟨559450529871731852372352462846932634361996749601505280000000000000000, 1480157752047448516357328019378035021768935367058844651763007488000000, 1612902300816535099822340114901318485947391862508322068862801819992064⟩⟩
  have hm : InCell k c Cells.B.Block042.start Cells.B.Block042.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift42 hm) (v := (769/360)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right46 : conjugate Profile.B validB (1139/360) ≤ (38351427804532534912405692519293860159620465638995843/1047498361538242356466700358959838529281953373779296875) := by
  let k : Knot := ⟨70271024223999628923938789573417631380653304426004480000000000000000, 249977833024219052824273342346890456500498904572190573941751808000000, 2389300189857130604230732328272217051314857075221596984295495579992064⟩
  let c : Step := ⟨3432499345007457187902632266563080430676261563158199568320380589298725, ⟨70319553936861507120709465533067781678568120243978240000000000000000, 250131372819037373307553380463926657553710805867789558694805504000000, 2389079602432917558781216899546810564308380496781365226592737179992064⟩⟩
  have hm : InCell k c Cells.B.Block019.start Cells.B.Block019.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift19 hm) (v := (1139/360)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node46 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/80) ≤ (11840249842628514667413057485729854186802075280788996643025684/25729609924965408559672426637970302620413682582250637451171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/80))/(9/10) = (769/360) by norm_num,
    show ((477/200 : ℝ)+(37/80))/(9/10) = (1139/360) by norm_num]
  linarith only [left46,right46]

private theorem left47 : conjugate Profile.B validB (476/225) ≤ (74417815947870969492766822870136532873174681779152093/189346151272996479601262266145797290334901415087890625) := by
  let k : Knot := ⟨577697701907798054358126623675389146377967497159639040000000000000000, 1518947439109284800185163598043273386867358779991983384831197184000000, 1597761229455198607213882069722115737966324298118545804439787419992064⟩
  let c : Step := ⟨620459720118154552795769652987312654083482045839447017114000256150255, ⟨578085939610693079932292031352590348761286023703429120000000000000000, 1519768790122315663674536871693493295737632524005268707975626752000000, 1597442241807465171822219009005896392027206852084745422519080859992064⟩⟩
  have hm : InCell k c Cells.B.Block042.start Cells.B.Block042.steps := mem_of_lookup (i := 112) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift42 hm) (v := (476/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right47 : conjugate Profile.B validB (1433/450) ≤ (38019621391582051731962436665986149377014851239620843/1094246804464283339867769763258125955734555416748046875) := by
  let k : Knot := ⟨66922474036530033346762148357557260824531012985815040000000000000000, 239348851329669265078737516205401810183871198527176860221046784000000, 2404859941071716691298941564099276285766772094596754364982302619992064⟩
  let c : Step := ⟨3585687173853427089052968438709117909340283967289120654912633288471925, ⟨66971003749391911543532824317207411122445828803788800000000000000000, 239503390745844586835708177659625908840893424687823437934100480000000, 2404629509127464604749274861447981238923206123422255619846379419992064⟩⟩
  have hm : InCell k c Cells.B.Block018.start Cells.B.Block018.steps := mem_of_lookup (i := 75) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift18 hm) (v := (1433/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node47 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/1000) ≤ (13587580837948465825134195878511535211662423858026455267949908852/28587361341863762484583398542470032855736754771734485857958984375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/1000))/(9/10) = (476/225) by norm_num,
    show ((477/200 : ℝ)+(481/1000))/(9/10) = (1433/450) by norm_num]
  linarith only [left47,right47]

end SpencerDiscrepancy.WallData.B
