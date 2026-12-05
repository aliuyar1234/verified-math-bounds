import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left104 : conjugate Profile.A validA (1921/1800) ≤ (534141912492964187869295365946458376349456074348691927/242268838697285108127173881480801769488384000000000000) := by
  rw [conjugate_tail validA (v := (1921/1800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right104 : conjugate Profile.A validA (7619/1800) ≤ (812113520749564149221515040382316120093448505230099413/488931842413244498048814728711983227241206922119140625000) := by
  let k : Knot := ⟨1214270121242628551321919199485269411345429407203328000000000000000, 5535069635033766391720514715306519115967976406518570574539653120000, 1007461525999816310712261738435726727754874892680661810784710015582208⟩
  let c : Step := ⟨15572841135254127334165050778811947179517218533186728716437962155197500, ⟨1214910221464685814659463700908298019364061684170752000000000000000, 5537779025562782609736096869536796515675140951084458651502510080000, 1007419644712825268428672715420099055519358659003157024896658815582208⟩⟩
  have hm : InCell k c Cells.A.Block007.start Cells.A.Block007.steps := mem_of_lookup (i := 1) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift7 hm) (v := (7619/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node104 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2849/2000) ≤ (261783815255872541352937935761209091759293960999858420634686689318637/106782267989062766029495609379727926354732293732486348800000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2849/2000))/(9/10) = (1921/1800) by norm_num,
    show ((477/200 : ℝ)+(2849/2000))/(9/10) = (7619/1800) by norm_num]
  linarith only [left104,right104]

private theorem left105 : conjugate Profile.A validA (157/150) ≤ (3065912364480872383094276502358172437165244709309254253/1346414430990221662866063695309234612731904000000000000) := by
  rw [conjugate_tail validA (v := (157/150)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right105 : conjugate Profile.A validA (319/75) ≤ (89811454332101118659012996252463246772970864632684657/57598360683438231256203330341856198705267640136718750000) := by
  let k : Knot := ⟨1141298695928100530841846037260008097221349832916992000000000000000, 5225446349834849700301280633842629386140195258854159368773959680000, 1012378159480498359204072315221591828904180981399422972281695615582208⟩
  let c : Step := ⟨16510953848543162450995944048833403878891185476451235136339765767245000, ⟨1141938796150157794179390538683036705239982109884416000000000000000, 5228168959666883712272874852515642758080471529751050325736816640000, 1012333755251968649365224344784748293780447952348188094160121215582208⟩⟩
  have hm : InCell k c Cells.A.Block006.start Cells.A.Block006.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift6 hm) (v := (319/75)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node105 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1443/1000) ≤ (88500943985364545559963334213809154293044654055077529000285238549729/34955228559471270927112883923465886207746490698511155200000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1443/1000))/(9/10) = (157/150) by norm_num,
    show ((477/200 : ℝ)+(1443/1000))/(9/10) = (319/75) by norm_num]
  linarith only [left105,right105]

private theorem left106 : conjugate Profile.A validA (3731/3600) ≤ (1322342769139104303862176235723839966896174937132537537/571368544361296294830901233757820102377472000000000000) := by
  rw [conjugate_tail validA (v := (3731/3600)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right106 : conjugate Profile.A validA (15349/3600) ≤ (806209260573878536768888729176447144010243240469943163/533660330716240899143238124639410372764505910034179687500) := by
  let k : Knot := ⟨1106733283937008310614442960416463264215206876676096000000000000000, 5078246348541841630728586921646269832145975504378448844779683840000, 1014811616235508136675448828838783093410493015795190040445791615582208⟩
  let c : Step := ⟨16997476600035152298924646606980441295065624060737842678719524756681250, ⟨1107373384159065573951987461839491872233839153643520000000000000000, 5080975501104272828499468445749521968848016842375598105742540800000, 1014765903562436680404621762890505603819453713270458430341983615582208⟩⟩
  have hm : InCell k c Cells.A.Block005.start Cells.A.Block005.steps := mem_of_lookup (i := 89) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift5 hm) (v := (15349/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node106 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5809/4000) ≤ (1414598234032035644642384031976060641675344595327480079533905344099717/549749072173571920453000443243263446597651270067945472000000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5809/4000))/(9/10) = (3731/3600) by norm_num,
    show ((477/200 : ℝ)+(5809/4000))/(9/10) = (15349/3600) by norm_num]
  linarith only [left106,right106]

private theorem left107 : conjugate Profile.A validA (1847/1800) ≤ (9315061674504843104787637793059242225050714991927762759/3959916328087483139034426186681777595088896000000000000) := by
  rw [conjugate_tail validA (v := (1847/1800)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right107 : conjugate Profile.A validA (7693/1800) ≤ (3217593357252455470054638726587047106354014912856725777/2198349431269408765935172453560174918770275467773437500000) := by
  let k : Knot := ⟨1072807972167973353724584384995947039227696197402624000000000000000, 4933423597256561944379373895443395848111077065861703645748264960000, 1017270857132940979484653058753683015768890271196380721765625215582208⟩
  let c : Step := ⟨17504764203923424765493084946971536726701426433413542905617131448242500, ⟨1073448072390030617062128886418975647246328474370048000000000000000, 4936159361817652802920336151382448169303559419643489322711121920000, 1017223780170749707684836775617376863659070495736872679588703615582208⟩⟩
  have hm : InCell k c Cells.A.Block005.start Cells.A.Block005.steps := mem_of_lookup (i := 36) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift5 hm) (v := (7693/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node107 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2923/2000) ≤ (5131015861508304737643238410794837169992698036341490605237233799906403/1961896103027418075345858887219860030300436721262500249600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2923/2000))/(9/10) = (1847/1800) by norm_num,
    show ((477/200 : ℝ)+(2923/2000))/(9/10) = (7693/1800) by norm_num]
  linarith only [left107,right107]

private theorem left108 : conjugate Profile.A validA (7351/7200) ≤ (9344392819770399593663839864555423453439460207927762759/3940084586866687676643484961870296034312192000000000000) := by
  rw [conjugate_tail validA (v := (7351/7200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right108 : conjugate Profile.A validA (30809/7200) ≤ (401541289136326616839267750165959209987933291761729394/278723440358397215076976027055474884592157862152099609375) := by
  let k : Knot := ⟨1056805466616541770285971849420231838761889273217024000000000000000, 4864988137047869752814753188949134801852399931157970009676840960000, 1018456492122798358107773250653688047312811895938476811463110015582208⟩
  let c : Step := ⟨17755095826645713564069156777843668011435437327448861196007999217663125, ⟨1057445566838599033623516350843260446780521550184448000000000000000, 4867727089326656617624681204648638247761880958461460646639697920000, 1018408741923755627576955234940420937437119165358148732876434815582208⟩⟩
  have hm : InCell k c Cells.A.Block005.start Cells.A.Block005.steps := mem_of_lookup (i := 11) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift5 hm) (v := (30809/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node108 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11729/8000) ≤ (20882815523853844882880524185488971541586698493403892050344254917532399/7919947220557678849706351181467810812012225093507389849600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11729/8000))/(9/10) = (7351/7200) by norm_num,
    show ((477/200 : ℝ)+(11729/8000))/(9/10) = (30809/7200) by norm_num]
  linarith only [left108,right108]

private theorem left109 : conjugate Profile.A validA (1219/1200) ≤ (3124574655011985360846680645350534893942735141309254253/1306750948548630738084181245686271491178496000000000000) := by
  rw [conjugate_tail validA (v := (1219/1200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right109 : conjugate Profile.A validA (5141/1200) ≤ (89156297573609632673804691705355075557037594524090907/62874607816266943698064472584612575035225001159667968750) := by
  let k : Knot := ⟨1040162860843052923509814812421488030277450072064000000000000000000, 4793730073251368090061790251512797044328941304444292232642560000000, 1019707690982382434415833379125977934993157916500803970063609215582208⟩
  let c : Step := ⟨18023425243040545387952231202271197352146677391667378250964351499533125, ⟨1040802961065110186847359313844516638296082349031424000000000000000, 4796472389508921913657847969756187010749797048986423509605416960000, 1019659219143582477436578453884004080510603920416877506544479615582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (5141/1200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node109 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5883/4000) ≤ (787579516026336985701879090297763539966923110827312712497831740928493/296265694037134641737997954471513404019741922239420825600000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5883/4000))/(9/10) = (1219/1200) by norm_num,
    show ((477/200 : ℝ)+(5883/4000))/(9/10) = (5141/1200) by norm_num]
  linarith only [left109,right109]

private theorem left110 : conjugate Profile.A validA (14591/14400) ≤ (9388389537668734326978142971799695296022578031927762759/3910336975035494483057073124653073693147136000000000000) := by
  rw [conjugate_tail validA (v := (14591/14400)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right110 : conjugate Profile.A validA (61729/14400) ≤ (400835258934552512669533856812932453277143870310166894/284924635769986130380400999538762545016938266387939453125) := by
  let k : Knot := ⟨1032481658178365763459280795345144734053862748454912000000000000000, 4760812085411260267969077722473717300269197434223450349088276480000, 1020291562911716170660250087660291021141207289667091919199481215582208⟩
  let c : Step := ⟨18150121155806909767252413079590429599821655694446573629149577643224375, ⟨1033121758400423026796825296768173342072495025422336000000000000000, 4763555971464103751253520925066863253565930224635059514051133440000, 1020242750339466416398723214361150562398713234971431331565612415582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 101) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (61729/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node110 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (23569/16000) ≤ (21447478468098554403592321356860031158508192081029952953138452655086517/8035028735371740459964364635721296113913240180267725619200000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23569/16000))/(9/10) = (14591/14400) by norm_num,
    show ((477/200 : ℝ)+(23569/16000))/(9/10) = (61729/14400) by norm_num]
  linarith only [left110,right110]

private theorem left111 : conjugate Profile.A validA (7277/7200) ≤ (9403055110301512571416244007547785910216950639927762759/3900421104425096751861602512247332912758784000000000000) := by
  rw [conjugate_tail validA (v := (7277/7200)) (by norm_num) (by norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right111 : conjugate Profile.A validA (30883/7200) ≤ (400724756609032747297957970067204322697919890131260644/287112185544014106253880159791844876180906725067138671875) := by
  let k : Knot := ⟨1024160355291621340071202276845772829811643147878400000000000000000, 4725129589020576232435002639581028147283011401186730244571136000000, 1020928743323776731096644758742078733907242538433493196371602815582208⟩
  let c : Step := ⟨18289471315282127133696923228571462199513879936280167624937810262550625, ⟨1024800455513678603408746778268801437830275424845824000000000000000, 4727875188189712341393109962558242282039617666947261777533992960000, 1020879555985999573036136240774803334057791429713516778046303615582208⟩⟩
  have hm : InCell k c Cells.A.Block004.start Cells.A.Block004.steps := mem_of_lookup (i := 88) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift4 hm) (v := (30883/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node111 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11803/8000) ≤ (21645753319661535079890076639841218133633787488636436479850443201656723/8076187082911754597557756395078856355561681138188694323200000000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11803/8000))/(9/10) = (7277/7200) by norm_num,
    show ((477/200 : ℝ)+(11803/8000))/(9/10) = (30883/7200) by norm_num]
  linarith only [left111,right111]

end SpencerDiscrepancy.WallData.A
