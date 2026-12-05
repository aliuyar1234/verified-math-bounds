import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left8 : conjugate Profile.B validB (4733/1800) ≤ (1937839958737608455183815898098091364541857864892268/14601424581839871032234478615507155713335304541015625) := by
  let k : Knot := ⟨227119056193589960886763491162703394241338028117196800000000000000000, 697418243605825185869143704228343136666080135079353512131297280000000, 1985841023649923538490688202816535048499522686606981615262832539992064⟩
  let c : Step := ⟨1244015204217859402718161843894472618704778556471568742197455817755510, ⟨227313175045037473673846195001303995432997291389091840000000000000000, 697928677831356246268289371734211828029078043370605996423512064000000, 1985521240212843596792949249903698233781056826014873901737645979992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 74) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (4733/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right8 : conjugate Profile.B validB (4807/1800) ≤ (49176606653792977666782449252633211212466497939620843/406935182439243903912364094927336234990350762060546875) := by
  let k : Knot := ⟨208871884157523758900989330334246882225367280559063040000000000000000, 649061901934374242263040543352045971384798907594990131383107584000000, 2016963599588397674018670431524215968754740201325113217085020059992064⟩
  let c : Step := ⟨1333467238203598722415782619517258097028946688778190236923313329574485, ⟨209066003008971271688072034172847483417026543830958080000000000000000, 649580333496006928860704911879757977599583816115974639995322368000000, 2016620821835183359779835893661825759884222140275039630057215899992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 108) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (4807/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node8 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/2000) ≤ (25663867150879959109546066685901731757417319425764576642847902/91092005086992501411956735637429824967351331413867860771484375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/2000))/(9/10) = (4733/1800) by norm_num,
    show ((477/200 : ℝ)+(37/2000))/(9/10) = (4807/1800) by norm_num]
  linarith only [left8,right8]

private theorem left9 : conjugate Profile.B validB (4203/1600) ≤ (5607196551632783460503393694873403891915503938482177/42004301810233760739915592677512114588182281298828125) := by
  let k : Knot := ⟨228283769302275037609259714194307001391293607748567040000000000000000, 700479617508461198409744518779514262248626554401087210844585984000000, 1983925695367409171548370072904366991096592112558299383106836379992064⟩
  let c : Step := ⟨1238777733412934420525577545126552415526400366427393862850923355159595, ⟨228477888153722550396342418032907602582952871020462080000000000000000, 700989559557536503068842430088314757576535961243187428896800768000000, 1983607258261475285079021537522101735279005968934695060860508059992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 80) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (4203/1600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right9 : conjugate Profile.B validB (4277/1600) ≤ (5453114455122545893691794295616809875048247565044677/45390823672425426099220641169925582838664757666015625) := by
  let k : Knot := ⟨207901289900286194965575811141243876267070964199587840000000000000000, 646468420541745721558538263754202863477908322757461687522033664000000, 2018681481864354509630281243129907481277376244064442403797800859992064⟩
  let c : Step := ⟨1338651977140443586114624643593429786258289509215828041921284341973215, ⟨208095408751733707752658514979844477458730227471482880000000000000000, 646987293526599759015576509526792312382120818135655888294248448000000, 2018337371335116264983363182919934229786288794794329856513873819992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 103) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (4277/1600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node9 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/16000) ≤ (222402661532198605605099194139128689051830354270323145810302492/789196936783856533647277370609418888650516125115244063310546875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/16000))/(9/10) = (4203/1600) by norm_num,
    show ((477/200 : ℝ)+(333/16000))/(9/10) = (4277/1600) by norm_num]
  linarith only [left9,right9]

private theorem left10 : conjugate Profile.B validB (3779/1440) ≤ (50546855813025288133851443067166229910865169729152093/376456179494954851006665845305785684368151877587890625) := by
  let k : Knot := ⟨229448482410960114331755937225910608541249187379937280000000000000000, 703538043527902142615427453179343153231033769218865863157874688000000, 1982018411732662342078541882579773956575226808061881217213470619992064⟩
  let c : Step := ⟨1233591991153932508268060598988365193806367203867206324014267460536815, ⟨229642601262407627118838641064511209732908450651832320000000000000000, 704047495466749652916671079088339151543627398917767893690089472000000, 1981701307660663870371820741856701650057473917597345136649901979992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 86) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (3779/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right10 : conjugate Profile.B validB (3853/1440) ≤ (24509400596965256135059068574373734754491824066724484/205217556096221492402455810884084895497984561767578125) := by
  let k : Knot := ⟨206736576791601118243079588109640269117115384568217600000000000000000, 643353321911390829841447357620692612923193809014805456968744960000000, 2020751790221628219297372938262013178890625841999326984540723099992064⟩
  let c : Step := ⟨1344935997512955755782700969866672095303668776654935748485808900215750, ⟨206930695643048631030162291948240870308774647840112640000000000000000, 643872726876913788203482431272331430106012177867499692300959744000000, 2020406064337829524763044762672439477253904556502748706378291099992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 97) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (3853/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node10 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/1600) ≤ (3004774057142955354283035706866456692366072115968182259912752058/10659362800284664552299812912453394114794094537713186703369140625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/1600))/(9/10) = (3779/1440) by norm_num,
    show ((477/200 : ℝ)+(37/1600))/(9/10) = (3853/1440) by norm_num]
  linarith only [left10,right10]

private theorem left11 : conjugate Profile.B validB (37753/14400) ≤ (50630092356727433710294603804796992294124143267589593/374889196508378372482612771935677148942633068408203125) := by
  let k : Knot := ⟨230613195519645191054252160257514215691204767011307520000000000000000, 706593534010475266954538013151595422830657955301240893071163392000000, 1980119093453385091308453834074991633328983991869379970989496219992064⟩
  let c : Step := ⟨1228457216463532932183660758883151750567824412628947846519936809282555, ⟨230807314371092703841334864096114816882864030283202560000000000000000, 707102497884965406620988497517785116648255041952183084883378176000000, 1979803309313726320741172074556817942129854961899754368054794139992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 92) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (37753/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right11 : conjugate Profile.B validB (38567/14400) ≤ (24480448398875768127754620937247768480073215076958859/206186943431636562626061034591174929171150530566406250) := by
  let k : Knot := ⟨205571863682916041520583365078036661967159804936847360000000000000000, 640235022642524462122692730746005200526443072649338459055456256000000, 2022831852699119554271144462247801593306610494107537018165073819992064⟩
  let c : Step := ⟨1351289079323956324759773033924166761246052779956408506821301530778860, ⟨205765982534363554307666068916637263158819068208742400000000000000000, 640754962093804349082380445502536963213208573504758746227671040000000, 2022484493707999756581941389055902162875590262528229724456949659992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 91) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (38567/14400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node11 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/16000) ≤ (501227542138462186765697358364554574728514975099828633573611563/1777522626254845412989401344091013480623488477946521202568359375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/16000))/(9/10) = (37753/14400) by norm_num,
    show ((477/200 : ℝ)+(407/16000))/(9/10) = (38567/14400) by norm_num]
  linarith only [left11,right11]

private theorem left12 : conjugate Profile.B validB (3143/1200) ≤ (104278893432301812507963137191710033876421163578663/767655153219221152788850430612496028355894921875000) := by
  let k : Knot := ⟨231972027479777780563831087127718424032819609914572800000000000000000, 710154579017056726212346865876406708972545700777422928876666880000000, 1977913185284229636323615944130599240908636559691879351964866459992064⟩
  let c : Step := ⟨1222530068762215822043502594876883548403243738385814211844735956977840, ⟨232166146331225293350913790966319025224478873186467840000000000000000, 710662976042138625806482715361426327007869226802358531248881664000000, 1977598924762335006625067050710530881314496523433495988613355419992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (3143/1200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right12 : conjugate Profile.B validB (3217/1200) ≤ (5429510055123814898480130309448427866226331980200927/46000653798070346355167091420221453330960777490234375) := by
  let k : Knot := ⟨204601269425678477585169845885033656008863488577372160000000000000000, 637633984077945712875031175778488267544970373234309937114382336000000, 2024572766696430920037734954059103763600076853208445523218339739992064⟩
  let c : Step := ⟨1356636896500043225157465013657823705102931539459466669936078858323985, ⟨204795388277125990372252549723634257200522751849267200000000000000000, 638154370867535651692887356737339627343787318810350235806597120000000, 2024224033008802875552020944383402350089371262166851761979463579992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 86) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (3217/1200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node12 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/4000) ≤ (11132423291853197396825134322540504344615110806052425645628917/39465489609171881434921688892670265493674643096290798976562500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/4000))/(9/10) = (3143/1200) by norm_num,
    show ((477/200 : ℝ)+(111/4000))/(9/10) = (3217/1200) by norm_num]
  linarith only [left12,right12]

private theorem left13 : conjugate Profile.B validB (18821/7200) ≤ (50851975210075350377995552097379647114826691977277093/370027136179385421339955315068765373510465061572265625) := by
  let k : Knot := ⟨234301453697147934008823533190925638332730769177313280000000000000000, 716250025647470477729088734092651320496294526068617143583244288000000, 1974156254096582837933049826670611079419008971596741669577758619992064⟩
  let c : Step := ⟨1212524953934599363688237936896932920047397154093253053542670216245655, ⟨234495572548595446795906237029526239524390032449208320000000000000000, 716757457255779248355603352645729276162291394619198528995459072000000, 1973844565464482727473400457048391231535138045103779688841942939992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 111) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (18821/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right13 : conjugate Profile.B validB (19339/7200) ≤ (48717035670811258429991150289905388618233598587902093/417649676834060624526284140869414200562747322119140625) := by
  let k : Knot := ⟨202465962059755836927260103660427042900611592586526720000000000000000, 631903794788946916494000458158802529071526244224170395500019712000000, 2028427196360255056633865174373657145440069398340788591562004379992064⟩
  let c : Step := ⟨1368577073543376274957339962253369068816719868484911344077068141624735, ⟨202660080911203349714342807499027644092270855858421760000000000000000, 632425171994091363838211649867801597463697576510767530032234496000000, 2028075393360578964719194419714768886289587429641014677994936219992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 75) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (19339/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node13 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/8000) ≤ (6019559186813180384864183574270452840751733915259942872742334196/21322986229061977161434230802273480769971432826615604643173828125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/8000))/(9/10) = (18821/7200) by norm_num,
    show ((477/200 : ℝ)+(259/8000))/(9/10) = (19339/7200) by norm_num]
  linarith only [left13,right13]

private theorem left14 : conjugate Profile.B validB (587/225) ≤ (25514446208316306676546103466760565794149677319771359/183516204369554835385920238478978574415996379589843750) := by
  let k : Knot := ⟨236630879914518087453815979254132852632641928440053760000000000000000, 722333930641505982662313999238974545485600975811487600209821696000000, 1970429912957020358453983405625388826909584860945423475445012379992064⟩
  let c : Step := ⟨1202711668917019802017558170945983379706438445366012625714253475492340, ⟨236824998765965600240898683092733453824301191711948800000000000000000, 722840404690104959730111396257225059556955979182912014102036480000000, 1970120746903423570788828323710903497625009325948868064438589339992064⟩⟩
  have hm : InCell k c Cells.B.Block032.start Cells.B.Block032.steps := mem_of_lookup (i := 123) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift32 hm) (v := (587/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right14 : conjugate Profile.B validB (1211/450) ≤ (6939028726762775836522527843798088532771063003450299/60195537101260413971489846717728930023626170458984375) := by
  let k : Knot := ⟨200330654693833196269350361435820429792359696595681280000000000000000, 626162658483303439376621491078830466825705327730417915645657088000000, 2032315767202270835046960675320014895081594262230672593140520859992064⟩
  let c : Step := ⟨1380763965666914836188040239011074704206981276671953820596981704341935, ⟨200524773545280709056433065274421030984018959867576320000000000000000, 626685034872096984822279383001618294904730176305374187457871872000000, 2031960831470585219287728906358278873181493766231731742079129499992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (1211/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node14 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/1000) ≤ (301476081140028907067360467725647698206038234385036736748497193/1066937683342478769995802762014493121106286942933705298763671875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/1000))/(9/10) = (587/225) by norm_num,
    show ((477/200 : ℝ)+(37/1000))/(9/10) = (1211/450) by norm_num]
  linarith only [left14,right14]

private theorem left15 : conjugate Profile.B validB (2083/800) ≤ (2843120252119672926507850115585775053383247248733276/20214014243524378618191879964640120264638712548828125) := by
  let k : Knot := ⟨239154424983335753685891129155940668124212350974689280000000000000000, 728911911650997047571452252986130522102595917288469508168613888000000, 1966426886497125275035306977726830530761432299218998506149058459992064⟩
  let c : Step := ⟨1192290773497351296472806772635196453060382307852150157256855526870870, ⟨239348543834783266472973832994541269315871614246584320000000000000000, 729417357035924793521299943898697399830909879363569887500828672000000, 1966120399212842120791864380461678048381605079996820331319203739992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (2083/800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right15 : conjugate Profile.B validB (2157/800) ≤ (5381572728890608627900163105632893020687105189575927/47240610941923591124308641984736420043658952880859375) := by
  let k : Knot := ⟨198195347327910555611440619211213816684107800604835840000000000000000, 620410477624339325100818209940316376397213221541597849231294464000000, 2036239188722850868551560633690484964210525823700839798390855579992064⟩
  let c : Step := ⟨1393205324827483389353863912402932456170683121461355860696150258149225, ⟨198389466179358068398523323049814417875767063876730880000000000000000, 620933862147002830463543183480188945517036659568946978643509248000000, 2035881054846495619088807482704105876528894253975046725445293979992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 53) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (2157/800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node15 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/8000) ≤ (335410310687833985491307512328347188023226000727017658148660206/1185803927872845814140842086231339009233586777252390971240234375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/8000))/(9/10) = (2083/800) by norm_num,
    show ((477/200 : ℝ)+(333/8000))/(9/10) = (2157/800) by norm_num]
  linarith only [left15,right15]

end SpencerDiscrepancy.WallData.B
