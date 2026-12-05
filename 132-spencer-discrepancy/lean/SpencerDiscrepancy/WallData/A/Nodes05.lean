import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left40 : conjugate Profile.A validA (57/25) ≤ (12622678699052973910534508111455249802175285077748974/44678891514299855112966177563106178750926361083984375) := by
  let k : Knot := ⟨139777405290200480492917686743911075812693056822444032000000000000000, 385935145977804658333982641355385600122371416687354605905148641280000, 542724957666142136979519227927062553036770526534510743785516415582208⟩
  let c : Step := ⟨230535034795845455061695839959711177838872117839522258485905957478125, ⟨139859338118623810200123382926058737639077988274274304000000000000000, 386121960302952420000835356620212951901832686758585079756394332160000, 542645598139171466637024034690491689151693967717602737655852415582208⟩⟩
  have hm : InCell k c Cells.A.Block060.start Cells.A.Block060.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift60 hm) (v := (57/25)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right40 : conjugate Profile.A validA (151/50) ≤ (2184113352617850924512630730592094306332405964403273/42707497144371392510652336489784872062921875000000000) := by
  let k : Knot := ⟨30724810658748640202136068305373184894349294436352000000000000000000, 104961064590476981995899681725382094008999336850774974089134080000000, 718840919598787392483258314972218214067170892526772759695404415582208⟩
  let c : Step := ⟨798815856294882405425819770280341456599058019051910851645873099560000, ⟨30745293865854472628937492350910100350945527299309568000000000000000, 105022925196136447673120276732151440904099672322236934183945502720000, 718772173379206958366769939896678724842020957014994177731014015582208⟩⟩
  have hm : InCell k c Cells.A.Block042.start Cells.A.Block042.steps := mem_of_lookup (i := 124) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift42 hm) (v := (151/50)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node40 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/1000) ≤ (5830487572246953462602823299669041258521399496079562471648539/15726848572393535795677259957193939675399420587789062500000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/1000))/(9/10) = (57/25) by norm_num,
    show ((477/200 : ℝ)+(333/1000))/(9/10) = (151/50) by norm_num]
  linarith only [left40,right40]

private theorem left41 : conjugate Profile.A validA (4067/1800) ≤ (8320505008407705880075171600823704236976062812128600777/28222590793437221278868971258077681238642895507812500000) := by
  let k : Knot := ⟨144939173480870252046876546219213770874943738287751168000000000000000, 397651548078859998597881134118345133928685565577147443621627166720000, 537788096244148829688845594968613805965844522488180179446214015582208⟩
  let c : Step := ⟨224727602462028745422095421925000995110647774581136837267785766187500, ⟨145021106309293581754082242401361432701328669739581440000000000000000, 397836663279787659749487658238720353422983908283039748128872857600000, 537710735871377580734063580417025384626660652578481161349574015582208⟩⟩
  have hm : InCell k c Cells.A.Block060.start Cells.A.Block060.steps := mem_of_lookup (i := 89) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift60 hm) (v := (4067/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right41 : conjugate Profile.A validA (5473/1800) ≤ (34300480460724413590682869768582625154501035831071099/706519833250810777857832919342883544934830261230468750) := by
  let k : Knot := ⟨29311469368446202752837809163326018389209226892279808000000000000000, 100678196474104004069346366535479905146732652642498594491145912320000, 723684704322392133415628942499626037309052695346593395406482815582208⟩
  let c : Step := ⟨832617649750875732302263732589001528650426758270590837688658385230625, ⟨29331952575552035179639233208862933845805459755237376000000000000000, 100740473811472826524564791484893544894233513171808800857957335040000, 723613049115093407952484305372724201041216239007074207587577215582208⟩⟩
  have hm : InCell k c Cells.A.Block042.start Cells.A.Block042.steps := mem_of_lookup (i := 55) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift42 hm) (v := (5473/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node41 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (703/2000) ≤ (2709279764160263657362686468402724744473621845249422573961275309/7101326111138214667574365022506166704557177968139865722656250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(703/2000))/(9/10) = (4067/1800) by norm_num,
    show ((477/200 : ℝ)+(703/2000))/(9/10) = (5473/1800) by norm_num]
  linarith only [left41,right41]

private theorem left42 : conjugate Profile.A validA (403/180) ≤ (8469313131856543966855101798281298985058983123416100777/27536940420133974655209682106662127701780262695312500000) := by
  let k : Knot := ⟨150182874499963353308041101876664127763579351204888576000000000000000, 409445673484612582350344812820539500986829080298504161397351383040000, 532897009468203471437877992550451174829726986448472017499794815582208⟩
  let c : Step := ⟨219267984468507616273370227967694165471877616319074489072898173567500, ⟨150264807328386683015246798058811789589964282656718848000000000000000, 409629105298205125110260855557498483575130829302616534768597073920000, 532821528517801972442214056780867235461128375278054787754438015582208⟩⟩
  have hm : InCell k c Cells.A.Block061.start Cells.A.Block061.steps := mem_of_lookup (i := 25) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift61 hm) (v := (403/180)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right42 : conjugate Profile.A validA (551/180) ≤ (5026152134727645070467008827860353325858320389704382027/109082643518959338281384483865181315775982704589843750000) := by
  let k : Knot := ⟨27939094492355430157142398112352682797261625074122752000000000000000, 96491368059538717288270463506466164547987428340490125866780590080000, 728589263602558978207916370788111099005728964165965474828332415582208⟩
  let c : Step := ⟨868590737386741240232487884228336682601122157084834325662150000996250, ⟨27959577699461262583943822157889598253857857937080320000000000000000, 96554067350844212213962920673921373620405858518825290697592012800000, 728514512545619671125904683350334452112688578926343724234386815582208⟩⟩
  have hm : InCell k c Cells.A.Block041.start Cells.A.Block041.steps := mem_of_lookup (i := 116) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift41 hm) (v := (551/180)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node42 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/100) ≤ (17514399979055130667140956593287449444157059572837418703734153669/44573662229224731811876033338429075904706698319164439355468750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/100))/(9/10) = (403/180) by norm_num,
    show ((477/200 : ℝ)+(37/100))/(9/10) = (551/180) by norm_num]
  linarith only [left42,right42]

private theorem left43 : conjugate Profile.A validA (1331/600) ≤ (958460111872259273261052237602777194894436833201441753/2988043037593353991149184380586486532476315429687500000) := by
  let k : Knot := ⟨155508508347479784276411353716262146478599895573856256000000000000000, 421315122067780058898731213051794960012233052732355857856321290240000, 528048023870434994297479786902398971793317168056989361193823615582208⟩
  let c : Step := ⟨214135611264672882494377870756641013568540361120691763289269550972500, ⟨155590441175903113983617049898409808304984827025686528000000000000000, 421496884967584312057971162116125309809263905062427784251566981120000, 527974309691448755297872020398270886358233288947704728103366015582208⟩⟩
  have hm : InCell k c Cells.A.Block061.start Cells.A.Block061.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift61 hm) (v := (1331/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right43 : conjugate Profile.A validA (1849/600) ≤ (276450752415791163762373039026089224897017032287634939/6323156349222746627564301504053752348206414184570312500) := by
  let k : Knot := ⟨26628169237582154841851259197990093575102721844838400000000000000000, 92465041970541784560806037374372171747925556272993852022849536000000, 733477163533107666770910472376879891663981985757177793456582015582208⟩
  let c : Step := ⟨906287448291552571983240237200401522446033143553209937183497892634375, ⟨26648652444687987268652683243527009031698954707795968000000000000000, 92528161775694796054913019783480278164987315825667171349660958720000, 733399168291235248331131684413740990807392565261206542068166015582208⟩⟩
  have hm : InCell k c Cells.A.Block041.start Cells.A.Block041.steps := mem_of_lookup (i := 52) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift41 hm) (v := (1849/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node43 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (777/2000) ≤ (4087596676274867008059803704322105976529177967567405918862924661/10093231825318313155061716186854150310905939210410099121093750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(777/2000))/(9/10) = (1331/600) by norm_num,
    show ((477/200 : ℝ)+(777/2000))/(9/10) = (1849/600) by norm_num]
  linarith only [left43,right43]

private theorem left44 : conjugate Profile.A validA (989/450) ≤ (1098538277367713870255292007521390044062433738823838769/3284727898453549892220316153966134129331225433349609375) := by
  let k : Knot := ⟨160998007851842874659192997920155488846390302846484480000000000000000, 433437563932109875390984368490894802354990522857955614721782579200000, 523165504250699949119682130085622381099455165780955594572639615582208⟩
  let c : Step := ⟨209242030474751631600660444716247943980642062054672619396696856303125, ⟨161079940680266204366398694102303150672775234298314752000000000000000, 433617646360204150178462080159637875324985730520662115965028270080000, 523093474641076561290532351192193539981991372385088205046623615582208⟩⟩
  have hm : InCell k c Cells.A.Block062.start Cells.A.Block062.steps := mem_of_lookup (i := 29) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift62 hm) (v := (989/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right44 : conjugate Profile.A validA (698/225) ≤ (4929426954565035499849393204592557148586650729552819527/118852560452225743356159993609330219102070586425781250000) := by
  let k : Knot := ⟨25358210397020544380162968374701335266136284341469184000000000000000, 88538314603699994172681348529271338705374731336524858880541327360000, 738419889574427456350565627698139735106812976679305374312902015582208⟩
  let c : Step := ⟨946385509126006424056638753830857091449374926730307543720076897778750, ⟨25378693604126376806964392420238250722732517204426752000000000000000, 88601859632151710718190406593438436541035218946949779359352750080000, 738338443487065239100190133099911272018834619729315265856351615582208⟩⟩
  have hm : InCell k c Cells.A.Block040.start Cells.A.Block040.steps := mem_of_lookup (i := 118) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift40 hm) (v := (698/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node44 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/1000) ≤ (38715071108959734666260860982176542042759694058962264230440050889/92690431236616137517940652505340776239278112702425256591796875000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/1000))/(9/10) = (989/450) by norm_num,
    show ((477/200 : ℝ)+(407/1000))/(9/10) = (698/225) by norm_num]
  linarith only [left44,right44]

private theorem left45 : conjugate Profile.A validA (3919/1800) ≤ (8956471362866455906660784956746149456550668190136413277/25693293749138421652629792744725845999937267578125000000) := by
  let k : Knot := ⟨166651373013052624456386034488344154866950573022773248000000000000000, 445805515869611050804566356569238250851500444348549807929735249920000, 518250292199191354052341507461270964624330044177002483028012415582208⟩
  let c : Step := ⟨204587606639542480706529477679186758172764869930723623891451424915000, ⟨166815238669899283870797426852639478519720435926433792000000000000000, 446162273001950278074185327498416511586902110809064344624226631680000, 518109437463585950443664205505484486240379485792823166976863615582208⟩⟩
  have hm : InCell k c Cells.A.Block062.start Cells.A.Block062.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift62 hm) (v := (3919/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right45 : conjugate Profile.A validA (5621/1800) ≤ (2441172174214416128745948502074468475532217284261370701/62059163689930835962906295215379902006841566040039062500) := by
  let k : Knot := ⟨24149701177776431198878949688023323326958545426972672000000000000000, 84776571049074561990249844242388103916873430266447777382667386880000, 743331791637135330918861712245529770756023034157940870824799615582208⟩
  let c : Step := ⟨988315152844138794006886995803545070481610978316309910307015834741875, ⟨24170184384882263625680373733560238783554778289930240000000000000000, 84840538641325811334003455821097363551879388856791488517478809600000, 743246737077969178891512612157356534383892133645053900650130815582208⟩⟩
  have hm : InCell k c Cells.A.Block040.start Cells.A.Block040.steps := mem_of_lookup (i := 59) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift40 hm) (v := (5621/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node45 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (851/2000) ≤ (40794469628063950784522381239189272128300427635363951360680208869/94643909352753116272858896186988986612887103224938258007812500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(851/2000))/(9/10) = (3919/1800) by norm_num,
    show ((477/200 : ℝ)+(851/2000))/(9/10) = (5621/1800) by norm_num]
  linarith only [left45,right45]

private theorem left46 : conjugate Profile.A validA (647/300) ≤ (126862108188127815379737025971651076378818779932943891/349254405525113989231577108962578540402215423583984375) := by
  let k : Knot := ⟨172386671002685703960784767238680482713895774650892288000000000000000, 458234726806150298345978425756974423773021242926387971308933611520000, 513372062287122328348423707914126141610801917384766939913465215582208⟩
  let c : Step := ⟨200232204618407999033320242024639987142017159449855649976182453853125, ⟨172550536659532363375196159602975806366665637554552832000000000000000, 458588126400800079959952160302785209607043684563351015907424993280000, 513234206164239458858929705080111870484439360957017259957497215582208⟩⟩
  have hm : InCell k c Cells.A.Block062.start Cells.A.Block062.steps := mem_of_lookup (i := 116) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift62 hm) (v := (647/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right46 : conjugate Profile.A validA (943/300) ≤ (67143190901851113887062916469121512973897018484506391/1800130224162662135285007128085825325334550384521484375) := by
  let k : Knot := ⟨23002641579849815297999203137956057757569505101348864000000000000000, 81182533676226558934175767831493763372570754919226913705227714560000, 748200439552735147094018683414159078465663973512434844622073215582208⟩
  let c : Step := ⟨1032038644845097641484399391975379883740291852749784991779715794993125, ⟨23023124786955647724800627183492973214165737964306432000000000000000, 81246920103175629870626195500605637736785268772022533448039137280000, 748111622142896672316568179414238442697821197456747563402079615582208⟩⟩
  have hm : InCell k c Cells.A.Block040.start Cells.A.Block040.steps := mem_of_lookup (i := 3) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift40 hm) (v := (943/300)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node46 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/250) ≤ (3587282847769008269368741181683889445786291860519030768961698948/8060584553565776272668280707435003659147105069737415130615234375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/250))/(9/10) = (647/300) by norm_num,
    show ((477/200 : ℝ)+(111/250))/(9/10) = (943/300) by norm_num]
  linarith only [left46,right46]

private theorem left47 : conjugate Profile.A validA (769/360) ≤ (2329732785137787361684692513521033875794045829608224413/6157053841071583781771838707088138452740303161621093750) := by
  let k : Knot := ⟨178285834649165442879594892353312134213610839182671872000000000000000, 470897731621216168118883980531092558317403261166261049238623354880000, 508459660237121686168984456667597021192693559625632682532089215582208⟩
  let c : Step := ⟨196106722881783518231232158144842062340368781530868591001648321975625, ⟨178449700306012102294006284717607457866380702086332416000000000000000, 471247750096807671929224391145047785341854528659237069965114736640000, 508324644431151468070721189902810426453132721025122756962758015582208⟩⟩
  have hm : InCell k c Cells.A.Block063.start Cells.A.Block063.steps := mem_of_lookup (i := 24) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift63 hm) (v := (769/360)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right47 : conjugate Profile.A validA (1139/360) ≤ (171024919116633984251684644160677350512019637695594559/4836758697281872211574304823719892357525577209472656250) := by
  let k : Knot := ⟨21896548396134864250722304678962623101372930501640192000000000000000, 77694148366003459503224318213681284881039862671976344617410887680000, 753104548087343504664835905185201631510008678638458769484230015582208⟩
  let c : Step := ⟨1078380415998085803347826093939065669034307104955556485983454073785625, ⟨21917031603240696677523728724499538557969163364597760000000000000000, 77758956669700913921263117954392967473460403714518889928222310400000, 753011742497312655854805904081181403606046668555861483511033215582208⟩⟩
  have hm : InCell k c Cells.A.Block039.start Cells.A.Block039.steps := mem_of_lookup (i := 77) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift39 hm) (v := (1139/360)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node47 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/80) ≤ (4875672565198062384082639763664939728038059745942010731819522442/10605852746638011959679353802426642046396936512824076617431640625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/80))/(9/10) = (769/360) by norm_num,
    show ((477/200 : ℝ)+(37/80))/(9/10) = (1139/360) by norm_num]
  linarith only [left47,right47]

end SpencerDiscrepancy.WallData.A
