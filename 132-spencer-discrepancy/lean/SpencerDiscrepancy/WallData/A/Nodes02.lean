import SpencerDiscrepancy.WallData.A.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left16 : conjugate Profile.A validA (587/225) ≤ (6452119844650240281277697109655088156857282576350475777/46866656140389151895897258753815833128479268554687500000) := by
  let k : Knot := ⟨74968538007346682093212006665110571142212278424698880000000000000000, 228351402955742691225401246561043050056838680869226908289807155200000, 620968464120762588149847796244411022038622607581023158485855615582208⟩
  let c : Step := ⟨373184423319885238298986575022341085312251649563526374936050435632500, ⟨75009504421558346946814854756184402055404744150614016000000000000000, 228458278717348151601834456607631556661098039279892864447430000640000, 620904231499170570142376146098552138642270817430819152308678015582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 46) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (587/225)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right16 : conjugate Profile.A validA (1211/450) ≤ (767029732357918645636270862521054405077439759733995019/6738641524176530098687611298859930948061684906005859375) := by
  let k : Knot := ⟨63293109957022198816400300709068760882359546538885120000000000000000, 197420448698195128275050626518313924701096658676145266407296204800000, 640579703373566100068551408741534092701423197458340475650911615582208⟩
  let c : Step := ⟨429261442271673004709752789099822698717792087760546912823890409133125, ⟨63334076371233863670003148800142591795552012264800256000000000000000, 197530699121883809135807588742922731195624322582024434212919050240000, 640505818757642981388663905838742283326910069787428570455289215582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (1211/450)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node16 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/1000) ≤ (502877138321944686788218211015531144912740120075507512628817041/1799593953425698756544912284781618198223620255115463661718750000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/1000))/(9/10) = (587/225) by norm_num,
    show ((477/200 : ℝ)+(37/1000))/(9/10) = (1211/450) by norm_num]
  linarith only [left16,right16]

private theorem left17 : conjugate Profile.A validA (2083/800) ≤ (522348269894524257571980729428609377424108951872189/3749884043320786782937950221256319775667968750000000) := by
  let k : Knot := ⟨75746899877368314311666120395513358492869127217086464000000000000000, 230380157084325125680259182078740606035173432422107969556641218560000, 619752925645233462356259989356752278839128492952184902625734015582208⟩
  let c : Step := ⟨370044392674756893014454057950404018055286921393981895832039776290000, ⟨75787866291579979165268968486587189406061592943001600000000000000000, 230486823673574047841737605821496093935426400617008270162264064000000, 619689233486714424710099012652446135403333005271263452362386815582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 65) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (2083/800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right17 : conjugate Profile.A validA (2157/800) ≤ (3146017859433311587095929352356272487223848311593408/27973180925172407299090211700293406394362335205078125) := by
  let k : Knot := ⟨62637647329635561158754731251887466271280094924242944000000000000000, 195654707235178950962131985471397847215566224793825700621330677760000, 641767323774586624060969779664936981652297034422198131783314815582208⟩
  let c : Step := ⟨433009729160655819693326086536567392134487913183038411271887336428125, ⟨62678613743847226012357579342961297184472560650158080000000000000000, 195765162016946390915354657638387667972289099691897716298953523200000, 641692794002332443889860551796717462763198021002903851660946815582208⟩⟩
  have hm : InCell k c Cells.A.Block051.start Cells.A.Block051.steps := mem_of_lookup (i := 1) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift51 hm) (v := (2157/800)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node17 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (333/8000) ≤ (1692940812396346141724098759708329129749202621726659603347067/6051916503800733098763222421928039541837572224376953125000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/8000))/(9/10) = (2083/800) by norm_num,
    show ((477/200 : ℝ)+(333/8000))/(9/10) = (2157/800) by norm_num]
  linarith only [left17,right17]

private theorem left18 : conjugate Profile.A validA (1871/720) ≤ (6495405033667451967070910915706885270816443044746569527/46085785302483482699189953012772625343201270019531250000) := by
  let k : Knot := ⟨76525261747389946530120234125916145843525976009474048000000000000000, 232404952742245026164183326452767273086902636202742539687475281920000, 618547559058910652777662870747974882764700013276508043848134015582208⟩
  let c : Step := ⟨366966594754129937500785743657636025289596545518724459766692918428750, ⟨76566228161601611383723082216989976756718441735389184000000000000000, 232511411909004379552827945868831958682917560957446748389098127360000, 618484396651948268050547564117866044137870694763378534178041215582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 84) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (1871/720)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right18 : conjugate Profile.A validA (389/144) ≤ (6096066588338593022393112406954610674673463748387975777/54860236181585302294368078764652912312906073242187500000) := by
  let k : Knot := ⟨61982184702248923501109161794706171660200643309600768000000000000000, 193885680835309195333601752265277034644107970443104401203365150720000, 642965378454223820204296441045652419777402222642547148800863615582208⟩
  let c : Step := ⟨436834783802171615774654734368225602585118584467408360235512960292500, ⟨62023151116460588354712009885780002573393109035515904000000000000000, 193996341769969609518237552823403308631381614349845777008987996160000, 642890190312348605037577463293011162077101778088435458956537215582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (389/144)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node18 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/800) ≤ (31522235911782351265645413369143534780263122464575848676978403989/112551917594731082179815539351730855519692997845839274707031250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/800))/(9/10) = (1871/720) by norm_num,
    show ((477/200 : ℝ)+(37/800))/(9/10) = (389/144) by norm_num]
  linarith only [left18,right18]

private theorem left19 : conjugate Profile.A validA (18673/7200) ≤ (3257563342491851399569406977026006094270325305448089451/22843552940964184815518864144034910173501006958007812500) := by
  let k : Knot := ⟨77344590031623243602177195947392764107375290527776768000000000000000, 234532076324360067908082687789755834931061338096565872247932190720000, 617289520634502444652130501104592195147002132425416979438841215582208⟩
  let c : Step := ⟨363792036082743349305383187745103827526279462526783085879725536004375, ⟨77385556445834908455780044038466595020567756253691904000000000000000, 234638319004169622947756587692370526007154855497716136373555036160000, 617226904633587897690565376380536566458111543367192502944607615582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 104) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (18673/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right19 : conjugate Profile.A validA (19487/7200) ≤ (3040135362194092854983859301091910188712432774437933201/27690765914158558463385634530020804989491160766601562500) := by
  let k : Knot := ⟨61285755660650620989860744246451046135928725969043456000000000000000, 192002458488931975588996125262884742772377567276917354523776778240000, 644249984901203311809788817312717448461536287038163010955718015582208⟩
  let c : Step := ⟨440985696867572221626930227471211655393402744916940399852442712016875, ⟨61326722074862285843463592337524877049121191694958592000000000000000, 192113340468976233514433113262443018112890227892745241433399623680000, 644174082302851539215776610140163393897264747368624949694508415582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (19487/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node19 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (407/8000) ≤ (15793917220369445684024958465031647300728656736556988359066493472/56319248301897462482927985253755956265924117326484934002685546875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/8000))/(9/10) = (18673/7200) by norm_num,
    show ((477/200 : ℝ)+(407/8000))/(9/10) = (19487/7200) by norm_num]
  linarith only [left19,right19]

private theorem left20 : conjugate Profile.A validA (1553/600) ≤ (726474632457208250314372535686115580915968744068629253/5035101455317000479808137865359524499361833984375000000) := by
  let k : Knot := ⟨78122951901644875820631309677795551458032139320164352000000000000000, 236548849174737086548877017141530247092111398872152167434766254080000, 616104410912841452250087563617603151418548706439749773011398015582208⟩
  let c : Step := ⟨360836344841389989289526448996002501756036901534104829472357311665000, ⟨78163918315856540674234157768869382371224605046079488000000000000000, 236654887916866329029198230261647028590186572026386540360389099520000, 616042303646443099057088279973608929139575516068017114740370815582208⟩⟩
  have hm : InCell k c Cells.A.Block053.start Cells.A.Block053.steps := mem_of_lookup (i := 123) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift53 hm) (v := (1553/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right20 : conjugate Profile.A validA (1627/600) ≤ (673522925787598800580142880961185152302460023597535503/6209194656049076995064951694881415727577348144531250000) := by
  let k : Knot := ⟨60630293033263983332215174789269751524849274354401280000000000000000, 190226564552829641478693181381530391091349461195503909953811251200000, 645470246486976144738031504495617978536188258162799290172255615582208⟩
  let c : Step := ⟨444976754486545456897403886561645015622874109805987742422607737978750, ⟨60671259447475648185818022880343582438041740080316416000000000000000, 190337656505567665538189935916840727774937042780154253183434096640000, 645393656946518078212318424031344462751802778388280673859218815582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 80) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (1627/600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node20 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (111/2000) ≤ (26057684048101646977656706876428085485045478750978730922413257/92785577516982670519456475989507427274906861227912460937500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/2000))/(9/10) = (1553/600) by norm_num,
    show ((477/200 : ℝ)+(111/2000))/(9/10) = (1627/600) by norm_num]
  linarith only [left20,right20]

private theorem left21 : conjugate Profile.A validA (18599/7200) ≤ (6559227576227581884493985662917087032861476630336413277/44932898034432092196999502275352421267509236328125000000) := by
  let k : Knot := ⟨78942280185878172892688271499272169721881453838467072000000000000000, 238667598540395245771104540315207546519311854923256681691223162880000, 614867270253732941499675660766860158335596473774563975263890815582208⟩
  let c : Step := ⟨357786516512750550016112673580497545185456171246159116036581291235000, ⟨78983246600089837746291119590346000635073919564382208000000000000000, 238773424390657104130745977183106972478340470490275571736846008320000, 614805687924756175686561621908805367227416663376869007010246015582208⟩⟩
  have hm : InCell k c Cells.A.Block054.start Cells.A.Block054.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift54 hm) (v := (18599/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right21 : conjugate Profile.A validA (19561/7200) ≤ (6043754632771689101557068452477359692730915926497350777/56394574069718363676695122593202167262082563476562500000) := by
  let k : Knot := ⟨59974830405877345674569605332088456913769822739759104000000000000000, 188447294857404077299923228961070881291664404003456157799845724160000, 646701622047623035383467226411714369697305284764760644810386815582208⟩
  let c : Step := ⟨449052233202563863527765223810684887025898167231706904625527459837500, ⟨60015796820089010528172453423162287826962288465674240000000000000000, 188558598694526251845176904900687315277753849245412563877468569600000, 646624331034472610680275481475514920859679854484872284108434815582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 64) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (19561/7200)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node21 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (481/8000) ≤ (15864664706160750364160465498158557536172417234903918005352970553/56402712291749961036151597318970420636357120444382213867187500000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/8000))/(9/10) = (18599/7200) by norm_num,
    show ((477/200 : ℝ)+(481/8000))/(9/10) = (19561/7200) by norm_num]
  linarith only [left21,right21]

private theorem left22 : conjugate Profile.A validA (9281/3600) ≤ (3290400484037052236170103099410372786400441902241839451/22278781273731831642851933038044570339910049926757812500) := by
  let k : Knot := ⟨79761608470111469964745233320748787985730768356769792000000000000000, 240782107122930682574470682753359201194558003559553389995680071680000, 613640527826218548805217729444113585033184754814729999434591615582208⟩
  let c : Step := ⟨354797838232904353283577594016082969906747163413382974687526980904375, ⟨79802574884323134818348081411822618898923234082684928000000000000000, 240887721870166287359815875654120332604549185117306644713302917120000, 613579459909497530041776787858199314328527343259270984477126015582208⟩⟩
  have hm : InCell k c Cells.A.Block054.start Cells.A.Block054.steps := mem_of_lookup (i := 35) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift54 hm) (v := (9281/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right22 : conjugate Profile.A validA (9799/3600) ≤ (6022930745911402247048877537916891059711296644612975777/56884339874484989763396431489746418865619995117187500000) := by
  let k : Knot := ⟨59360334192702372870526883965980993215882836851032064000000000000000, 186776136145595252406295914414807015246940184272479578059503042560000, 647866340542069583934217465189418194038247931763642125494726015582208⟩
  let c : Step := ⟨452952084065960989658505975684096291023275518793289232177276792812500, ⟨59401300606914037724129732057054824129075302576947200000000000000000, 186887640396667673127240127120060565633576836646114360073125888000000, 647788378285348633321364920490841822403155187682325823465926015582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 49) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (9799/3600)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node22 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (259/4000) ≤ (63581662560968394777893262208076942875893723571044127348744270279/225669245596990804993597077995501109317383867547870324707031250000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/4000))/(9/10) = (9281/3600) by norm_num,
    show ((477/200 : ℝ)+(259/4000))/(9/10) = (9799/3600) by norm_num]
  linarith only [left22,right22]

private theorem left23 : conjugate Profile.A validA (2311/900) ≤ (828221234152592350911432604226953928602193859522276269/5478628895869895886832854658800365517044669769287109375) := by
  let k : Knot := ⟨81400265038578064108859156963702024513429397393375232000000000000000, 244998542978666246212384307511965272020233657683127326540593889280000, 611217413665430809935230202245622854825898246582738458172665215582208⟩
  let c : Step := ⟨348996772283381443744765494357432874800762877186073039674436877923125, ⟨81441231452789728962462005054775855426621863119290368000000000000000, 245103740744651552411602444321940362239863282282972932746216734720000, 611157344230025413089508712708537379092966204024669391635295615582208⟩⟩
  have hm : InCell k c Cells.A.Block054.start Cells.A.Block054.steps := mem_of_lookup (i := 75) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift54 hm) (v := (2311/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

private theorem right23 : conjugate Profile.A validA (2459/900) ≤ (2993276431831702946115239454665258384972521891030901951/28964138508100506217790332156455975498928129028320312500) := by
  let k : Knot := ⟨58090375352140762408838593142692234906916399347662848000000000000000, 183312807646261590558391292771272338459612501500283360085194833920000, 650305908107181309152939984142520814105094170517446818192633215582208⟩
  let c : Step := ⟨461264626762553475643593753051418875508453276865049705732192127699375, ⟨58131341766352427262441441233766065820108865073577984000000000000000, 183424731673347736859845591246049612381554623326940669586817679360000, 650226515092968532468057721277795957280261879947412411230662015582208⟩⟩
  have hm : InCell k c Cells.A.Block050.start Cells.A.Block050.steps := mem_of_lookup (i := 18) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validA (lift50 hm) (v := (2459/900)) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]) (by norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])]
  norm_num [k,c,Profile.A, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]

theorem node23 : wallDual (conjugate Profile.A validA) (477/200) (9/10) (37/500) ≤ (31963588462278508098145319849737751328667150934786751424041877711/113026613496404215133692906661411445842102021393738362170410156250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/500))/(9/10) = (2311/900) by norm_num,
    show ((477/200 : ℝ)+(37/500))/(9/10) = (2459/900) by norm_num]
  linarith only [left23,right23]

end SpencerDiscrepancy.WallData.A
