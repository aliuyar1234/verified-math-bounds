import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left56 : conjugate Profile.B validB (7061/3600) ≤ (44344603910734075190328553978324532926453706809615109/84284275796152478442568165098612832800355740234375000) := by
  let k : Knot := ⟨728722168333963002708470210106656873488874322693980160000000000000000, 1826619503267971729855188831580808128476066029733017349454299136000000, 1481358329861968985385337289203676151331090709866953652247664539992064⟩
  let c : Step := ⟨552374556538452794723443612732974768422590334575008976158700703787600, ⟨729110406036858028282635617783858075872192849237770240000000000000000, 1827381018802456271081781797042348249498304696109656170198728704000000, 1481074345817969406228919221569385501437770261090167784728893339992064⟩⟩
  have hm : InCell k c Cells.B.Block045.start Cells.B.Block045.steps := mem_of_lookup (i := 117) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift45 hm) (v := (7061/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right56 : conjugate Profile.B validB (12019/3600) ≤ (17861695801521387049419678717778969896608413438990109/765759527643071908949509738723933161382649581494140625) := by
  let k : Knot := ⟨46078962362353347833756823687817707870117619166085120000000000000000, 171454129034087007523135401896162098231716075345738586864484352000000, 2521278877291306566140851516356435141270283697136249404532397979992064⟩
  let c : Step := ⟨5018564560250347019775907458555694932480243326338349106499584777670590, ⟨46103227218784286932142161667642783019075027075072000000000000000000, 171535140648610669778685079899194706057939580083828132361011200000000, 2521117619834520351643766554969072205543165575157636032893491099992064⟩⟩
  have hm : InCell k c Cells.B.Block014.start Cells.B.Block014.steps := mem_of_lookup (i := 107) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift14 hm) (v := (12019/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node56 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2479/4000) ≤ (302036798213701618900616165557873657243882478916457487143000453/494730591567741113186709706644742487382511714989723239648437500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2479/4000))/(9/10) = (7061/3600) by norm_num,
    show ((477/200 : ℝ)+(2479/4000))/(9/10) = (12019/3600) by norm_num]
  linarith only [left56,right56]

private theorem left57 : conjugate Profile.B validB (439/225) ≤ (44932382523654982736066888692921721224895507624224484/83809452092886133890585416122930923127934436767578125) := by
  let k : Knot := ⟨739592824015023718785101625068290540221793065920102400000000000000000, 1847886853269344674745163142325906541285873871897061447738327040000000, 1473428579463112209348996006048283723848646542517300503893186459992064⟩
  let c : Step := ⟨549262700500678475912031943504882596552412619454622452727117140318150, ⟨739981061717918744359267032745491742605111592463892480000000000000000, 1848644292411473122164600278302251451560719649227465705922756608000000, 1473146195270973095346779135185525171401138106410498912487413659992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 17) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (439/225)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right57 : conjugate Profile.B validB (1507/450) ≤ (35573868818872529157587234215407206523112582868527093/1566716582588558940490080079035592092736219724853515625) := by
  let k : Knot := ⟨44938514110099210209645938636039175869119447443701760000000000000000, 167640693647676715687097591084568784302459715054382003567722496000000, 2528946218632442415452085582763375813714035170449927573680363419992064⟩
  let c : Step := ⟨5133901723388249679760292274911343781577396439356017458073165910917575, ⟨44962778966530149308031276615864251018076855352688640000000000000000, 167721951571107482072284022505169269373589347618836210824249344000000, 2528781255140319350149411976645780808109051172929484679203461019992064⟩⟩
  have hm : InCell k c Cells.B.Block014.start Cells.B.Block014.steps := mem_of_lookup (i := 60) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift14 hm) (v := (1507/450)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node57 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (629/1000) ≤ (2249852733847596580934705575795812449261831816067050477522762914/3623395490567164319257609306785802688088931490396811811376953125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(629/1000))/(9/10) = (439/225) by norm_num,
    show ((477/200 : ℝ)+(629/1000))/(9/10) = (1507/450) by norm_num]
  linarith only [left57,right57]

private theorem left58 : conjugate Profile.B validB (2329/1200) ≤ (722942360802049571396167209819327745639066253156093/1323428485548570476805403991106448562600177636718750) := by
  let k : Knot := ⟨750075241993189409287567632352723004571393282602434560000000000000000, 1868286840068622398896066633013105362680057836736741822877925376000000, 1465823371677494781797742797078406207870526718695106292958566299992064⟩
  let c : Step := ⟨546421946470150267725013906189685794689946019681707462565774857663740, ⟨750463479696084434861733040029924206954711809146224640000000000000000, 1869040369634791631787899570736241124787084165085337338662354944000000, 1465542447959608234758550568828909727452474502469005815656683419992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 44) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (2329/1200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right58 : conjugate Profile.B validB (4031/1200) ≤ (62512899894325285910581646763277286368717374685729/2828372540852550495372268531366742633984432080078125) := by
  let k : Knot := ⟨43798065857845072585535053584260643868121275721318400000000000000000, 163815545179323621867408598824275300379315557207635365870960640000000, 2536792169776745994264639845041693825165524223474522686681978779992064⟩
  let c : Step := ⟨5255049144673974431876115151179611974434806744278623750611261272968165, ⟨43822330714276011683920391564085719017078683630305280000000000000000, 163897055147785673861900432007864768056949807238947618567487488000000, 2536623313552982595227218632266538235830073178248285927930009499992064⟩⟩
  have hm : InCell k c Cells.B.Block014.start Cells.B.Block014.steps := mem_of_lookup (i := 13) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift14 hm) (v := (4031/1200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node58 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2553/4000) ≤ (30821759628356213725045159160343577339119687503894364261057307/48805773623253257180113891323088375548523755751022011201171875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2553/4000))/(9/10) = (2329/1200) by norm_num,
    show ((477/200 : ℝ)+(2553/4000))/(9/10) = (4031/1200) by norm_num]
  linarith only [left58,right58]

private theorem left59 : conjugate Profile.B validB (139/72) ≤ (92332995196348126831619725765952697542290180021495843/165902409684977291327732566002192359890554898388671875) := by
  let k : Knot := ⟨760945897674250125364199047314356671304312025828556800000000000000000, 1889331166896206640235357735368211170138401115653171395721953280000000, 1457977025160227707935212112372978179386376222717382259076700059992064⟩
  let c : Step := ⟨543637998385597833836545873534460952768324375581083050557610414031245, ⟨761334135377145150938364454991557873687630552372346880000000000000000, 1890080662905870822140409319842498727017776903700850421266382848000000, 1457697532711804929266002946081798069809361967135014103835678619992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 72) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (139/72)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right59 : conjugate Profile.B validB (1213/360) ≤ (17650338353627120057228216335708640865345916819849484/820437387286891205648876786908314062760724602392578125) := by
  let k : Knot := ⟨42706147318452813158194844492132262165037919816908800000000000000000, 160141937618790661327892695149832439307431759726851115167252480000000, 2544480040382773873963578308143869657635810865731171112456755099992064⟩
  let c : Step := ⟨5376907301976855155911518657965825679320446249495313316302770886086470, ⟨42730412174883752256580182471957337313995327725895680000000000000000, 160223694552443613799763606768232466221491380236822869943779328000000, 2544307268589867266222307474491417643689987099943997623987804059992064⟩⟩
  have hm : InCell k c Cells.B.Block013.start Cells.B.Block013.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift13 hm) (v := (1213/360)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node59 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/400) ≤ (12062390656317835350015465671329717797177936872547519329710614038/18780209783758625812133167965178051326149958562049951545107421875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/400))/(9/10) = (139/72) by norm_num,
    show ((477/200 : ℝ)+(259/400))/(9/10) = (1213/360) by norm_num]
  linarith only [left59,right59]

private theorem left60 : conjugate Profile.B validB (6913/3600) ≤ (13372845565280810503927754431970299195144448056419049/23586011677952616498622351944293284463410086181640625) := by
  let k : Knot := ⟨771816553355310841440830462275990338037230769054679040000000000000000, 1910262826980481250860227856450586689122304319718829041525981184000000, 1450169629930774907133717100723724418748846455247352347559925659992064⟩
  let c : Step := ⟨541015440462514214086853006490497703480528392329635115548996698444025, ⟨772204791058205867014995869953191540420549295598469120000000000000000, 1911008309437752778145695520595313726442133026871971322110410752000000, 1449891485778713364968776213268900174037183722614369626372904859992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 100) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (6913/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right60 : conjugate Profile.B validB (12167/3600) ≤ (2198573832333867827392013969191417535627020777754623/104996911800842007257802692808110244826760182470703125) := by
  let k : Knot := ⟨41614228779060553730854635400003880461954563912499200000000000000000, 156457084218074530757601078602939413668036068654619558223544320000000, 2552348628410372455893424302107464648608376871146813190396385179992064⟩
  let c : Step := ⟨5504953045730002983183619030577251938337780290005012800291069898954160, ⟨41638493635491492829239973379828955610911971821486080000000000000000, 156539093920570163133935439518711047356777855269047218280071168000000, 2552171742227635441764910671135947574673144344278232651755100059992064⟩⟩
  have hm : InCell k c Cells.B.Block013.start Cells.B.Block013.steps := mem_of_lookup (i := 51) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift13 hm) (v := (12167/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node60 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2627/4000) ≤ (3464428890784117709244817775036512125494649260397407248460024/5303405507216975961678097975853668614195256336246849658203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2627/4000))/(9/10) = (6913/3600) by norm_num,
    show ((477/200 : ℝ)+(2627/4000))/(9/10) = (12167/3600) by norm_num]
  linarith only [left60,right60]

private theorem left61 : conjugate Profile.B validB (13789/7200) ≤ (47130807512128372350166427639563588306953143554849484/82360043196163414667809404886682961558323316064453125) := by
  let k : Knot := ⟨777251881195841199479146169756807171403690140667740160000000000000000, 1920686578301617120387365897420497326088829991012294515947995136000000, 1446279773041515954762184008531438626892693043883805408718428059992064⟩
  let c : Step := ⟨539763697406596628487419829562033497015885464938026438721873498966230, ⟨778028356601631250627476985111209576170327193755320320000000000000000, 1922173401212253761595983138061896041816150961470275502076854272000000, 1445724771817150111645473003330715845711987327020614631496816539992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 113) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (13789/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right61 : conjugate Profile.B validB (24371/7200) ≤ (17557017135523208331152235491781781868116009629771359/849893058524348670445006014305643552933766861230468750) := by
  let k : Knot := ⟨41080401937579893566377199843852227184891589914787840000000000000000, 154651427024068213967726706281869176778088071490545841459953664000000, 2556264046988338728268677052626491925787014637440180873377290139992064⟩
  let c : Step := ⟨5569951178591332356660224045607576137153044186777492267731058725087780, ⟨41104666794010832664762537823677302333848997823774720000000000000000, 154733562503972677895194209565398750447512426593194910796480512000000, 2556085072273417812615924387662788439936253698208014783044065179992064⟩⟩
  have hm : InCell k c Cells.B.Block013.start Cells.B.Block013.steps := mem_of_lookup (i := 29) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift13 hm) (v := (24371/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node61 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5291/8000) ≤ (1060422815410006385796067084694648967384059113421904551818742561/1609651652363160422230295710854279762417179900354486160908203125) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5291/8000))/(9/10) = (13789/7200) by norm_num,
    show ((477/200 : ℝ)+(5291/8000))/(9/10) = (24371/7200) by norm_num]
  linarith only [left61,right61]

private theorem left62 : conjugate Profile.B validB (191/100) ≤ (10546922811580549076944917303619795607684899575982177/18261124999168024525168933052407450484151821923828125) := by
  let k : Knot := ⟨782687209036371557517461877237624004770149512280801280000000000000000, 1931082363030871948835554250526934089336155520178271949410009088000000, 1442398526963073246642516847567840529680910885941298384112916379992064⟩
  let c : Step := ⟨538551387861141244526848821652981637833406968203630223852845005869035, ⟨783463684442161608665792692592026409536786565368381440000000000000000, 1932565195768730636385146852546376993040783469214943147378868224000000, 1441844772271746344269364413504003862840795164714257583643760539992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 120) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (191/100)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right62 : conjugate Profile.B validB (339/100) ≤ (486626543211977419570930219232855617752630686636444/23877659355322512263264590315224944502659195068359375) := by
  let k : Knot := ⟨40570839952530172500285102267525649056786023826063360000000000000000, 152925248354690780187819562737021057541138465254526654512889856000000, 2560044905362622260210704265132569964789111064389911606391674779992064⟩
  let c : Step := ⟨5633539701533338373777780058810027803031651025648185471992721754211400, ⟨40595104808961111598670440247350724205743431735050240000000000000000, 153007505289018093416138907560889836033297729837325698889416704000000, 2559863887409367491535681279443750065116380950648609931142829979992064⟩⟩
  have hm : InCell k c Cells.B.Block013.start Cells.B.Block013.steps := mem_of_lookup (i := 8) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift13 hm) (v := (339/100)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node62 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/500) ≤ (359732998855297759173798228395435101440647771150408455447674022/541457150128788628162135464636783586755369696441150879052734375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/500))/(9/10) = (191/100) by norm_num,
    show ((477/200 : ℝ)+(333/500))/(9/10) = (339/100) by norm_num]
  linarith only [left62,right62]

private theorem left63 : conjugate Profile.B validB (2743/1440) ≤ (47796019701847942755248940660031432277931382599302609/81996000564445935549448773655288791367666655273437500) := by
  let k : Knot := ⟨788122536876901915555777584718440838136608883893862400000000000000000, 1941450243199663150361780221897945254647637821490932959192023040000000, 1438525886759524267754243903891480541126071339976977318123345819992064⟩
  let c : Step := ⟨537377868195198061220929943284615843138894615334920744794691807701000, ⟨788899012282691966704108400072843242903245936981442560000000000000000, 1942929094593057156503229756672853966041864737488501549800882176000000, 1437973338716318654729091961101241780316845942662840563767121819992064⟩⟩
  have hm : InCell k c Cells.B.Block046.start Cells.B.Block046.steps := mem_of_lookup (i := 127) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift46 hm) (v := (2743/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right63 : conjugate Profile.B validB (4889/1440) ≤ (17482582904666177790623491066461336362988390182505734/869537405235183975252128882671819802193632236083984375) := by
  let k : Knot := ⟨40061277967480451434193004691199070928680457737338880000000000000000, 151196503850086430835485120702025678244166331903647169325826048000000, 2563869222099395257314352350204703330096206387176727314405201819992064⟩
  let c : Step := ⟨5698694496373753261787914291227280235295916386006084781930341238998450, ⟨40085542823911390532578342671024146077637865646325760000000000000000, 151278883634440269517345210652286522551344355647753677382352896000000, 2563686110580064521140556100279474521548115846305693383602411419992064⟩⟩
  have hm : InCell k c Cells.B.Block012.start Cells.B.Block012.steps := mem_of_lookup (i := 115) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift12 hm) (v := (4889/1440)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node63 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (1073/1600) ≤ (19973445373196735624558669000440249852167670759351163873198339/29810502795577163316623319447520952391118822691590668457031250) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(1073/1600))/(9/10) = (2743/1440) by norm_num,
    show ((477/200 : ℝ)+(1073/1600))/(9/10) = (4889/1440) by norm_num]
  linarith only [left63,right63]

end SpencerDiscrepancy.WallData.B
