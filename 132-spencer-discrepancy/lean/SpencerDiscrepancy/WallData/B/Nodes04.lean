import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left32 : conjugate Profile.B validB (4363/1800) ≤ (28803219540974972231851210252071611731007004164693234/137856057504728232093434040369843733667891995458984375) := by
  let k : Knot := ⟨338543276924462300672235494519448478253755146184949760000000000000000, 978371502969072453685464152024557531580547896519699118262583296000000, 1830632679925571926162115054214975358031848420574462467180533659992064⟩
  let c : Step := ⟨903468386137451021776166694868408828898113636367722479128830349355570, ⟨338737395775909813459318198358049079445414409456844800000000000000000, 978842050977367373577055086667760356871631316448401699194798080000000, 1830400436601830759372477881225315808283549150178114270547875739992064⟩⟩
  have hm : InCell k c Cells.B.Block037.start Cells.B.Block037.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift37 hm) (v := (4363/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right32 : conjugate Profile.B validB (5177/1800) ≤ (43932292252650911071744632067451097697704141171183343/588893273520699547941423341827133734702686954052734375) := by
  let k : Knot := ⟨135203780033192656203103223585318729990676868874895360000000000000000, 445196914242814349906509069078518017028449205263446512087597056000000, 2172121058058263661178930154140422099882445532350239872662312859992064⟩
  let c : Step := ⟨1929717362679904860913127044294654596097626388467520029660777697928745, ⟨135300839458916412596644575504619030586506500510842880000000000000000, 445476078307021741333117396027428358432914862854722407993704448000000, 2171873033898776559123024049347957837164461724859594920065177499992064⟩⟩
  have hm : InCell k c Cells.B.Block026.start Cells.B.Block026.steps := mem_of_lookup (i := 65) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift26 hm) (v := (5177/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node32 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/2000) ≤ (3528857112649897642144263340806631601043494689831128102036986158/11201205115625158612628894455433605016152814481502802556533203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/2000))/(9/10) = (4363/1800) by norm_num,
    show ((477/200 : ℝ)+(407/2000))/(9/10) = (5177/1800) by norm_num]
  linarith only [left32,right32]

private theorem left33 : conjugate Profile.B validB (721/300) ≤ (3247369892918473776787327409426136020319976226623901/14873308738579044491970937233315805356523672265625000) := by
  let k : Knot := ⟨351743358822893170193859355544289359286585048673812480000000000000000, 1010234100930538508516762887964605751494082601412651044053188608000000, 1815068596052421713853526805934971177384224408703314477600675739992064⟩
  let c : Step := ⟨877277940281764818226702221133823859559730185336732637151903694371120, ⟨351937477674340682980942059382889960478244311945707520000000000000000, 1010700648939672643860853667969193973044936935620173383065403392000000, 1814843085179189183067042639428045284968519676780300995316357019992064⟩⟩
  have hm : InCell k c Cells.B.Block037.start Cells.B.Block037.steps := mem_of_lookup (i := 76) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift37 hm) (v := (721/300)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right33 : conjugate Profile.B validB (869/300) ≤ (268296236283323888583800476502018662569115755735989/3778787188129977324540201640978079012722371093750000) := by
  let k : Knot := ⟨129283155064043516197080756508000393645069339082096640000000000000000, 428106841140726117480595994636064142084178190064532860535046144000000, 2187550048985686632918923601481190700668215140504975304802375579992064⟩
  let c : Step := ⟨2005970580917456914714760601798057028810435883186321883821204238381600, ⟨129380214489767272590622108427300694240898970718044160000000000000000, 428387987644005408991576538712995100306359860804476660441153536000000, 2187292224095415158179721379102035656024988800986900179907450779992064⟩⟩
  have hm : InCell k c Cells.B.Block026.start Cells.B.Block026.steps := mem_of_lookup (i := 4) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift26 hm) (v := (869/300)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node33 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/500) ≤ (30707576815921443702567631752578137957154388739708951893053/95518071140070840949718322953334428240730863051516015625000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/500))/(9/10) = (721/300) by norm_num,
    show ((477/200 : ℝ)+(111/500))/(9/10) = (869/300) by norm_num]
  linarith only [left33,right33]

private theorem left34 : conjugate Profile.B validB (4289/1800) ≤ (59327815083637888156408097230186744853823685575089593/260098308113010923216916129720569015136814910595703125) := by
  let k : Knot := ⟨365331678424219065289648624246331442702733477706465280000000000000000, 1042753810219615091075326176347921946010258388183679619708223488000000, 1799507175568335413129167831798842023115665672476376853280921499992064⟩
  let c : Step := ⟨852304218332530212880070783513141534067381520271444106577890419923995, ⟨365525797275666578076731328084932043894392740978360320000000000000000, 1043216358874032892955447666539972568013991384949812841280438272000000, 1799288084377607185911591283671235154056945891437045266969466779992064⟩⟩
  have hm : InCell k c Cells.B.Block038.start Cells.B.Block038.steps := mem_of_lookup (i := 18) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift38 hm) (v := (4289/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right34 : conjugate Profile.B validB (5251/1800) ≤ (43015772992860226521164989702227595859233547175558343/636715460391859709094883163017897961108991634130859375) := by
  let k : Knot := ⟨123556648946341888978140993269282658491121072561192960000000000000000, 411459769620653269498863695847463183909481085201513628634710016000000, 2203067488885486327167328435105383308692656844689447006643885979992064⟩
  let c : Step := ⟨2086423693820155195525897773346998266529054489898306654206656230690785, ⟨123653708372065645371682345188582959086950704197140480000000000000000, 411742909896549901229385070110582577586497237049737052220817408000000, 2202799323457221194637435964675465681718843567439785426581657499992064⟩⟩
  have hm : InCell k c Cells.B.Block025.start Cells.B.Block025.steps := mem_of_lookup (i := 73) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift25 hm) (v := (5251/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node34 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/2000) ≤ (7506373660679287714218095358545741087375676381153809435176969492/22849948456098557754453299233222597100386600151155697549208984375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/2000))/(9/10) = (4289/1800) by norm_num,
    show ((477/200 : ℝ)+(481/2000))/(9/10) = (5251/1800) by norm_num]
  linarith only [left34,right34]

private theorem left35 : conjugate Profile.B validB (1063/450) ≤ (30117019170724624166692631341385981871483111217896359/126417640795473005267256240585092925072177159667968750) := by
  let k : Knot := ⟨379308235728439985959603300625574728502200433282908160000000000000000, 1075914718103866106344698836410867275362616752534849833387687936000000, 1783952593272763050414323680216981398825029774803460359459379099992064⟩
  let c : Step := ⟨828504339788424786950770460510319831882753472279980910808104506963300, ⟨379502354579887498746686004464175329693859696554803200000000000000000, 1076373269122592272021815787655505059419575756548552606319902720000000, 1783739620019289218957118166422521523429289225655810957198694299992064⟩⟩
  have hm : InCell k c Cells.B.Block038.start Cells.B.Block038.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift38 hm) (v := (1063/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right35 : conjugate Profile.B validB (661/225) ≤ (42586322870067651041497189187219804945751234947902093/662615458595374433836620480635790910663335743994140625) := by
  let k : Knot := ⟨118024261680087774546283933869165524528832069312184320000000000000000, 395263037698287265652088067083268721349307932122625790466588672000000, 2218664679202156233049408218986942629441810152491588629744261019992064⟩
  let c : Step := ⟨2171294210217629256859372177359664409086234263970095547187393692647135, ⟨118121321105811530939825285788465825124661700948131840000000000000000, 395548181960535632428232807543768155189997310038340111972696064000000, 2218385605472550283122805377418240004662013476802685893496739739992064⟩⟩
  have hm : InCell k c Cells.B.Block025.start Cells.B.Block025.steps := mem_of_lookup (i := 16) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift25 hm) (v := (661/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node35 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/1000) ≤ (1169394461626270110745124440648253946392032122303819605687761/3479140111839207050099649961196360134118193872911599755859375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/1000))/(9/10) = (1063/450) by norm_num,
    show ((477/200 : ℝ)+(259/1000))/(9/10) = (661/225) by norm_num]
  linarith only [left35,right35]

private theorem left36 : conjugate Profile.B validB (281/120) ≤ (17981644887527980820022530608192874886672807330434/72286252360818779876086854855343818030151513671875) := by
  let k : Knot := ⟨393673030735555932203723384682019216684985915403141120000000000000000, 1109700984984943760741309052815697834595411575526445855331581952000000, 1768406912029536507710667649595620621666666732089882937985013659992064⟩
  let c : Step := ⟨805836861630480314871620716622385939776094013254994442228078847800130, ⟨394061268438450957777888792359220419068304441946931200000000000000000, 1110610043003812322955797208345154233414741994910105445356011520000000, 1767992619213075432379473318138664365109878809874913695633971099992064⟩⟩
  have hm : InCell k c Cells.B.Block039.start Cells.B.Block039.steps := mem_of_lookup (i := 22) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift39 hm) (v := (281/120)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right36 : conjugate Profile.B validB (71/24) ≤ (4682492900072803976078468053339275690139087011138427/76601187992655069577220554906353192551864587060546875) := by
  let k : Knot := ⟨112783052691004929295050930226949292354031960971018240000000000000000, 379811273096804723200039596288665908165767163193702159696789504000000, 2234040556999202799472514060205591756014419804266928016871331739992064⟩
  let c : Step := ⟨2259098281575537665895588792534861411223620417470792123558998283397885, ⟨112880112116728685688592282146249592949861592606965760000000000000000, 380098392876152797070122580665018891850593180255289725362896896000000, 2233750197922105418413620312010470607817533475123164046546114459992064⟩⟩
  have hm : InCell k c Cells.B.Block024.start Cells.B.Block024.steps := mem_of_lookup (i := 90) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift24 hm) (v := (71/24)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node36 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/400) ≤ (149153557775446951986891208915115123525602284902258846499203074/433188157910115786005031158748058109006655134694984487294921875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/400))/(9/10) = (281/120) by norm_num,
    show ((477/200 : ℝ)+(111/400))/(9/10) = (71/24) by norm_num]
  linarith only [left36,right36]

private theorem left37 : conjugate Profile.B validB (2089/900) ≤ (8878374392936656855406465694939572803063986998919049/34190497110389718018153799419220131300965403369140625) := by
  let k : Knot := ⟨408426063445566904022008876415664907251089924067164160000000000000000, 1144096799020281307200710187663624909688394226581072546979905536000000, 1752871660579331014310766847935727228408722936447666742849116059992064⟩
  let c : Step := ⟨784260904572548554004424663437623918269450584265534190374208607514585, ⟨408814301148461929596174284092866109634408450610954240000000000000000, 1144997872984798723720044515326798559926121756613475008044335104000000, 1752468460285988436717818023007813377436169335212986773740656539992064⟩⟩
  have hm : InCell k c Cells.B.Block039.start Cells.B.Block039.steps := mem_of_lookup (i := 60) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift39 hm) (v := (2089/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right37 : conjugate Profile.B validB (2681/900) ≤ (20872289756291703136121113456350322216191578239380734/359077230497477796682324590261076270628173369482421875) := by
  let k : Knot := ⟨107638903127645840437359278504033360775061484265799680000000000000000, 364539788039870220093287386681665908451092201457648014593097728000000, 2249751634683224672158834206403533818030631168274459756346152859992064⟩
  let c : Step := ⟨2353287420287170806129966385727116421549742271385170623332631898118970, ⟨107735962553369596830900630423333661370891115901747200000000000000000, 364828926366400796660828389480503847785440486335475667299205120000000, 2249449169593913500415456171344290883084153929392974649994188699992064⟩⟩
  have hm : InCell k c Cells.B.Block024.start Cells.B.Block024.steps := mem_of_lookup (i := 37) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift24 hm) (v := (2681/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node37 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/125) ≤ (4187037152354554232731329681723489904639224312406306558272083326/11857513406979570901862712277750589040385773690262403732197265625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/125))/(9/10) = (2089/900) by norm_num,
    show ((477/200 : ℝ)+(37/125))/(9/10) = (2681/900) by norm_num]
  linarith only [left37,right37]

private theorem left38 : conjugate Profile.B validB (4141/1800) ≤ (63161416393581131649284901977979003523734410413683343/233069533365794076817411905383191633720219947802734375) := by
  let k : Knot := ⟨423567333858472901414459775826511800200512459274977280000000000000000, 1179086429123895191267726117477180145931193438707461085292658688000000, 1737349950661457967861511176128948763408617011144227647184639899992064⟩
  let c : Step := ⟨763734865842150375907533585489458395764187057991981911698700500110505, ⟨423955571561367926988625183503713002583830985818767360000000000000000, 1179979525857212151622450168294189166438449477925219486197088256000000, 1736957303112475085770905592856749362880936032741161998215485339992064⟩⟩
  have hm : InCell k c Cells.B.Block039.start Cells.B.Block039.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift39 hm) (v := (4141/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right38 : conjugate Profile.B validB (5399/1800) ≤ (41326039973726481568940823889970735329221129569620843/747812328586684343601903783841982575898159444091796875) := by
  let k : Knot := ⟨102785931841458020760291682539018330983579902468423680000000000000000, 350032631476720281261534053979361709611438515893621836247728128000000, 2265188777464059905990090322846668253478463716060634175183984539992064⟩
  let c : Step := ⟨2450471926555451267174597884010603400042513278822846114006307811352325, ⟨102882991267181777153833034458318631579409534104371200000000000000000, 350323753117181617298273409938482487950740858358880011833835520000000, 2264873821371688636076318159033782378476329058011446518579926939992064⟩⟩
  have hm : InCell k c Cells.B.Block023.start Cells.B.Block023.steps := mem_of_lookup (i := 115) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift23 hm) (v := (5399/1800)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node38 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (629/2000) ≤ (138376454774429268900089029171469294611918424923935570817466524/381715574572834010811998190671264139493441323485456513818359375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/2000))/(9/10) = (4141/1800) by norm_num,
    show ((477/200 : ℝ)+(629/2000))/(9/10) = (5399/1800) by norm_num]
  linarith only [left38,right38]

private theorem left39 : conjugate Profile.B validB (57/25) ≤ (7134929398675569825173474574279344241930727252075927/25234922976501856343454881415786291631726712255859375) := by
  let k : Knot := ⟨439096841974273924381076082914559895533253521026580480000000000000000, 1214654192795011313032474896848307444525962863433902265789841408000000, 1721842221707504406954414828536922241411189189848098606420531099992064⟩
  let c : Step := ⟨744220456964357304789725185400193515722201245522012004953693077425065, ⟨439485079677168949955241490591761097916572047570370560000000000000000, 1215539319351256970625983096740418637997526025587044648774270976000000, 1721459606808801627296759975370924501661202941152793036560209819992064⟩⟩
  have hm : InCell k c Cells.B.Block040.start Cells.B.Block040.steps := mem_of_lookup (i := 11) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift40 hm) (v := (57/25)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right39 : conjugate Profile.B validB (151/50) ≤ (649462968965773348046341150788480634788726022171561/12364175310790352245265899236116310861038349462890625) := by
  let k : Knot := ⟨98127079406717713870306790412603902383757583942942720000000000000000, 336010534422315171574634108665103152503420333497316407154573312000000, 2280623203986119787683835358952337523242853479862784744220989339992064⟩
  let c : Step := ⟨2552482742208698211066830620048045367028760274483815556933451451765905, ⟨98224138832441470263848142331904202979587215578890240000000000000000, 336303638987725477959971470816127544180008605563689677780680704000000, 2280295136571178536231513294269392807315787470168742606043289499992064⟩⟩
  have hm : InCell k c Cells.B.Block023.start Cells.B.Block023.steps := mem_of_lookup (i := 67) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift23 hm) (v := (151/50)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node39 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/1000) ≤ (1010321749945321208049232132936461328149060613344919502648735812/2712126795115493165418372689016520800671333900342391845126953125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/1000))/(9/10) = (57/25) by norm_num,
    show ((477/200 : ℝ)+(333/1000))/(9/10) = (151/50) by norm_num]
  linarith only [left39,right39]

end SpencerDiscrepancy.WallData.B
