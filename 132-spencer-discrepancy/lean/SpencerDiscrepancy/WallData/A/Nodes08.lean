import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left64 : conjugate Profile.A validA (2743/1440) ≤ (9079589526798082309024251501898496971433780695650026/15485464222057424012549966401790696691661468505859375) := by
  let k : Knot := ⟨251533783259622201121487279193321807001739557118935040000000000000000, 618689445830259836914266478509428896667337651249467718140271001600000, 453481516434144300041146039661159642524203187916245654337170815582208⟩
  let c : Step := ⟨166709542764440617383789493254593496280387963027045652934921764138125, ⟨251697648916468860535898671557617130654509420022595584000000000000000, 619001619850713559485360664144705454720261015479622944498762383360000, 453366740036127410264054245903487076707540277527506385978207615582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 87) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (2743/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right64 : conjugate Profile.A validA (4889/1440) ≤ (31802611726761792379346586769925964446794639141452832/1665482917511985007046196322801050721179621185302734375) := by
  let k : Knot := ⟨12371857091922785788060123504296935784124649226371072000000000000000, 46549009995274006256207307618752467603493936396062995122099322880000, 808145049499102602678344475540097445939473824002601672852319615582208⟩
  let c : Step := ⟨1803593371697523129352713547633733418271444541875967384092976284648125, ⟨12382098695475702001460835527065393512422765657849856000000000000000, 46583782871233643555179237907681433755644389515279267713505034240000, 808067440732959907000099818716208885420183171608048408124665215582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 112) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (4889/1440)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node64 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1073/1600) ≤ (24714989579134112899190297732410067821581742804758248777186468/36740293678075840888174993083604086505520083562797650146484375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1073/1600))/(9/10) = (2743/1440) by norm_num,
    show ((477/200 : ℝ)+(1073/1600))/(9/10) = (4889/1440) by norm_num]
  linarith only [left64,right64]

private theorem left65 : conjugate Profile.A validA (6839/3600) ≤ (6181166583109509225340174770427838585250882131216839451/10444991969412809852012403388366852393444987426757812500) := by
  let k : Knot := ⟨253336305484935454680012595200570367182208049059201024000000000000000, 622119016968103287689186480162217056766758001532070316179676200960000, 452220254905855961134334890083558845637280236892740514720198015582208⟩
  let c : Step := ⟨166340363306908885210090464072110663095042330807034814164112560744375, ⟨253500171141782114094423987564865690834977911962861568000000000000000, 622430322721112717276385416302211812405354912258956531082167582720000, 452105732680981500248772423096523834455886946921844157740690815582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 98) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (6839/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right65 : conjugate Profile.A validA (12241/3600) ≤ (4313705613173816046820807251806038813400876561618444527/229092293197824291900185012248982383084052447753906250000) := by
  let k : Knot := ⟨12218233038629042587049443162770069859652902754189312000000000000000, 46027014547393709006539687891353619582072983020638087819013652480000, 809316244444770160691094159846528525893297364360983014779334015582208⟩
  let c : Step := ⟨1824189783627056076064797805223476393525188375682165860430077287573750, ⟨12228474642181958800450155185538527587951019185668096000000000000000, 46061837800896918853380783950460456327611609697599680346419363840000, 809237749413385032183229715418833317913378018900435865571372415582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 97) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (12241/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node65 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2701/4000) ≤ (289087884463140482132793212326792117417434078915549303274815442213/426095369532044205977030249632797436696565779695146749365234375000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2701/4000))/(9/10) = (6839/3600) by norm_num,
    show ((477/200 : ℝ)+(2701/4000))/(9/10) = (12241/3600) by norm_num]
  linarith only [left65,right65]

private theorem left66 : conjugate Profile.A validA (4547/2400) ≤ (1383366232190024425707527421853842071011024293589723003/2316135059292157795373358503125342375578382324218750000) := by
  let k : Knot := ⟨255138827710248708238537911207818927362676540999467008000000000000000, 625539046683098133498360974249037359096261435455990929195081400320000, 450961745487400830467135153761847932383717966154674249011244415582208⟩
  let c : Step := ⟨165983886595063917692894501343318642834395593339830600419148650311250, ⟨255302693367095367652949303572114251015446403903127552000000000000000, 625849486060428756322855650558767762493423500155952063521572782080000, 450847468690066293213167271967655513749988724387275474761362815582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 109) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (4547/2400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right66 : conjugate Profile.A validA (8173/2400) ≤ (478465228180937819464999671862151668099165492599879253/25769070737572482424033824235799230193217673828125000000) := by
  let k : Knot := ⟨12054367381782383172638050798474746206883039850528768000000000000000, 45469381193417164232498965046527856938722476120058912148522270720000, 810580371474634756002093631478816062489751171865988198856338815582208⟩
  let c : Step := ⟨1846718954408728066068617839828953894500571158190293065238952924315000, ⟨12064608985335299386038762821243203935181156282007552000000000000000, 45504258821549580030973865472400041085513620869013086819927982080000, 810500907011240161856967757996221383909497921087921106954694015582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 81) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (8173/2400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node66 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5439/8000) ≤ (16362869182427621374919047218447302111452881240221344116830074873/23912962403917886345192114600151972219250051445152103320312500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5439/8000))/(9/10) = (4547/2400) by norm_num,
    show ((477/200 : ℝ)+(5439/8000))/(9/10) = (8173/2400) by norm_num]
  linarith only [left66,right66]

private theorem left67 : conjugate Profile.A validA (5449/2880) ≤ (12495924106736813778715080278347447677478236999855944527/20825390086343752088806861937736876636955135253906250000) := by
  let k : Knot := ⟨255958155994482005310594873029295545626525855517769728000000000000000, 627090457020874535700679077535141621746126018863991461883538309120000, 450390579588901845162935300087200103629303119338886921798495615582208⟩
  let c : Step := ⟨165826022801875889543533480908074639908844166654457248345609343413750, ⟨256122021651328664725006265393590869279295718421430272000000000000000, 627400503198595203353716117204531283496710519952622347506029690880000, 450276411477832406765134816119169581770513879283992813034745215582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 114) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (5449/2880)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right67 : conjugate Profile.A validA (1963/576) ≤ (1074835903842982900381895384644256908304093317303536913/58295753716652405372377501360128648775461919372558593750) := by
  let k : Knot := ⟨11982676156911969678833066639095542108796224830177280000000000000000, 45225141868867150714501241997883776164216901272381586408682291200000, 811138348636392028211087200567652375509426779449510807238290815582208⟩
  let c : Step := ⟨1856762912001201181327884628257046731312837403602918947829041339025625, ⟨11992917760464885892233778661863999837094341261656064000000000000000, 45260043497502553350024974974557725632249637938823872696088002560000, 811058451980703886356651583529578863600309331597885519250271615582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 74) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (1963/576)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node67 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (2183/3200) ≤ (297115259872939761811348235381285144093358026644047196030321433671/432362766657904740059615002793659316439556642341410629541015625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2183/3200))/(9/10) = (5449/2880) by norm_num,
    show ((477/200 : ℝ)+(2183/3200))/(9/10) = (1963/576) by norm_num]
  linarith only [left67,right67]

private theorem left68 : conjugate Profile.A validA (3401/1800) ≤ (1567729529041228372896128894106708844565045499998057519/2600736300482629549450390877167929663154150726318359375) := by
  let k : Knot := ⟨256777484278715302382651834850772163890375170036072448000000000000000, 628639902105193624377778730582991416493557447410670835915995217920000, 449819953547445380906267209255786926762613038860431343462854015582208⟩
  let c : Step := ⟨165670752971221982335421656203348222719457229733803154049799408233125, ⟨256941349935561961797063227215067487543145032939732992000000000000000, 628949555454371022561402793896073262191142451585878549954486599680000, 449705892336746416976818381357151931495594276475944363757612415582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 119) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (3401/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right68 : conjugate Profile.A validA (6139/1800) ≤ (1073999974518356873468203321293226471136975332596505663/58660648566525485653840774949068226373501592712402343750) := by
  let k : Knot := ⟨11900743328488639971627370456947880282411293378347008000000000000000, 44945804799714101353655409875976768766784667031367079277436600320000, 811779767986986972641136304311397610615918422762597605209746815582208⟩
  let c : Step := ⟨1868385083099934991407375733145842258205801912067206652074187483490625, ⟨11910984932041556185028082479716338010709409809825792000000000000000, 44980734017915408520474606441867821305465488100641511996842311680000, 811699371228352664438555272364721786998619626358035614299794815582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 66) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (6139/1800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node68 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (1369/2000) ≤ (74992533388808111029241625984578482815204901768045038671708580289/108665428251082519442541574364733729046772980528730539031982421875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1369/2000))/(9/10) = (3401/1800) by norm_num,
    show ((477/200 : ℝ)+(1369/2000))/(9/10) = (6139/1800) by norm_num]
  linarith only [left68,right68]

private theorem left69 : conjugate Profile.A validA (3019/1600) ≤ (38844861907966421740285160805007260833974618052763573/64144812373498222248616866046115480454372497558593750) := by
  let k : Knot := ⟨257760678219795258869120189036544105806994347458035712000000000000000, 630496644664670029478897537792399871961636387969265624722943508480000, 449135902356010427292162621450041487035035571875216276354706815582208⟩
  let c : Step := ⟨165487840580875719261408955148218016265982347102153914663467086835625, ⟨257924543876641918283531581400839429459764210361696256000000000000000, 630805827100764027456497351732178944727909999212919600009434890240000, 449021967077066589509297886530877551698148292939068924629036415582208⟩⟩
  have hm : InCell k c Cells.A.Block066.start Cells.A.Block066.steps := mem_of_lookup (i := 125) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift66 hm) (v := (3019/1600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right69 : conjugate Profile.A validA (5461/1600) ≤ (346391858656033986626190813817769308340986960465939/19052832505867263779981574232180978222567871093750000) := by
  let k : Knot := ⟨11818810500065310264421674274800218456026361926516736000000000000000, 44666246235669565250589175133001743031008001747971878642190909440000, 812425218260963076475209388604536057065227507516863523721260415582208⟩
  let c : Step := ⟨1880163160225055159494607348098038946994723752682866203228640722476250, ⟨11829052103618226477822386297568676184324478357995520000000000000000, 44701203216743393594224072947254275816929794843766059969596620800000, 812344314690733894334859209236547517758999932023802743990726015582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 58) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (5461/1600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node69 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (10989/16000) ≤ (24434320099716787415077049660941567455071813090093262187436651/35255292970168101116097432859278532003886954232827490234375000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(10989/16000))/(9/10) = (3019/1600) by norm_num,
    show ((477/200 : ℝ)+(10989/16000))/(9/10) = (5461/1600) by norm_num]
  linarith only [left69,right69]

private theorem left70 : conjugate Profile.A validA (13567/7200) ≤ (217797402596215413515833126882041046344050162916340369/358002281438130868899294290250549208234000122070312500) := by
  let k : Knot := ⟨258580006504028555941177150858020724070843661976338432000000000000000, 632041772635782958775703912320904209137912544293885732707400417280000, 448566432654529570250959437430422974913332311606653079235014015582208⟩
  let c : Step := ⟨165338246527306043851856941686779759879203130284493535643562034101875, ⟨258743872160875215355588543222316047723613524879998976000000000000000, 632350563038106926770017614664626877062831966460974642265891799040000, 448452600368289981761691431656696996631299291399388427325484415582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 2) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (13567/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right70 : conjugate Profile.A validA (24593/7200) ≤ (4286446067682445754772038096090725324867168041328600777/237432394294936503930704681204656322888768575195312500000) := by
  let k : Knot := ⟨11747119275194896770616690115421014357939546906165248000000000000000, 44421449699399250996674567339452182467591614455418998086350929920000, 812993336516379566614123604860457893439663021665286922781535615582208⟩
  let c : Step := ⟨1890599382149130615060911456058310063105507323553805505916565895007500, ⟨11757360878747812984017402138189472086237663337644032000000000000000, 44456431116984976484241926493972343104558888583436734997756641280000, 812911983874691468800128586758834002704696914183357176405241215582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (24593/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node70 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (5513/8000) ≤ (421403886178271796871075935919491042723368345884026270991391279/605444003751307568063632535502682941077094252440104699218750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5513/8000))/(9/10) = (13567/7200) by norm_num,
    show ((477/200 : ℝ)+(5513/8000))/(9/10) = (24593/7200) by norm_num]
  linarith only [left70,right70]

private theorem left71 : conjugate Profile.A validA (27097/14400) ≤ (6338409722680204314064948386718607699201295429948870701/10371006716035576564120344007015044814409987915039062500) := by
  let k : Knot := ⟨259563200445108512427645505043792665987462839398301696000000000000000, 633893339863532683657576663625059448786285325392923079978348707840000, 447883743319991020991206072243973834910263843000552255787052415582208⟩
  let c : Step := ⟨165162120761374927744126152916824120060241082201578864749085290501875, ⟨259727066101955171842056897408087989640232702301962240000000000000000, 634201660288777767524150432844913332625051230270329487904840089600000, 447770032293042750354760031980096759101443524191374466119314815582208⟩⟩
  have hm : InCell k c Cells.A.Block067.start Cells.A.Block067.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift67 hm) (v := (27097/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right71 : conjugate Profile.A validA (49223/14400) ≤ (18463885056164064998338216398127944595661215158284311/1029954123223199114677420881816038173383812713623046875) := by
  let k : Knot := ⟨11665186446771567063410993933273352531554615454334976000000000000000, 44141472052464630500497421206066172693016366238604338891105239040000, 813646491968322548078363732177355321119373189833726484051602815582208⟩
  let c : Step := ⟨1902678475156275317767597324037227660264748799082510856399707464953125, ⟨11675428050324483276811705956041810259852731885813760000000000000000, 44176481564198618866982035390447307921388793035418135450510950400000, 813564619562302246574823099243255891561667775708647817770642815582208⟩⟩
  have hm : InCell k c Cells.A.Block032.start Cells.A.Block032.steps := mem_of_lookup (i := 43) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift32 hm) (v := (49223/14400)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node71 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (11063/16000) ≤ (590904067036895563651466047162479471552133725837837595491270793/845365466347560800502613256731393016166828446751041564941406250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11063/16000))/(9/10) = (27097/14400) by norm_num,
    show ((477/200 : ℝ)+(11063/16000))/(9/10) = (49223/14400) by norm_num]
  linarith only [left71,right71]

end SpencerDiscrepancy.WallData.A
