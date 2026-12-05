import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left112 : conjugate Profile.B validB (14443/14400) ≤ (37283153761225111272285477553527406439082058587709509/15456142343134635189085791863665227825152000000000000) := by
  rw [conjugate_tail validB (v := (14443/14400)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right112 : conjugate Profile.B validB (61877/14400) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/76899864172933778690165882679734084906886940263437820402026515634639799324186414465155670251946767463495555303143168426629194968761337116068974889102251191657) := by
  apply (conjugate_log_upper validB (v := (61877/14400)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node112 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (23717/16000) ≤ (125402989451154152976129990185218680714019536150328313534757103314248180709674500609665287474162453307446135119738656335374467233650549747697787872563281157942233224921822636740190743/46754987896609627602746166534398240037725456316187505214644476318570972153030405290876586930224089886113138691841939090869920146434211117075113298078273586855509721667993600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23717/16000))/(9/10) = (14443/14400) by norm_num,
    show ((477/200 : ℝ)+(23717/16000))/(9/10) = (61877/14400) by norm_num]
  linarith only [left112,right112]

private theorem left113 : conjugate Profile.B validB (28849/28800) ≤ (3768506705746262936041054337453124848151166726958660409/1559070805794024792202573459702371180167168000000000000) := by
  rw [conjugate_tail validB (v := (28849/28800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right113 : conjugate Profile.B validB (123791/28800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/77171029411269486123886361875402690543431831887328600547721738249859663661890193152053016692440234688561040357925847839815217068972324980453202138154601191657) := by
  apply (conjugate_log_upper validB (v := (123791/28800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node113 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (47471/32000) ≤ (12720129516940453694249085385640296650919807109498109616483572606495781398487805790186483626327185303044975258907397761066408785063368266305900006829046086184003969660197933002609265043/4732835395096502693877132544686214724116335645180397081434706946939058847617474677892648722470979886265115055996219931597910533381956309796963566398781389674127946486433382400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(47471/32000))/(9/10) = (28849/28800) by norm_num,
    show ((477/200 : ℝ)+(47471/32000))/(9/10) = (123791/28800) by norm_num]
  linarith only [left113,right113]

private theorem left114 : conjugate Profile.B validB (2401/2400) ≤ (1257138293869596544527091813999993881985015178852886803/519023744977150476769160647058184783331328000000000000) := by
  rw [conjugate_tail validB (v := (2401/2400)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right114 : conjugate Profile.B validB (10319/2400) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/11803559006121862969395316999931086655882469892074698051438637473226965873531502144388629346449762139502724835719230230583031657373461752160014338470804937) := by
  apply (conjugate_log_upper validB (v := (10319/2400)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node114 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11877/8000) ≤ (1947078741103697956275361915336655971046666936678407118079107325349433197862520859663821030512609866696260788427402431528851219070829648374125168692045775948009904259978409113619763/722974075496568211359213641108186116205615375479234956742208507143161654861785102319905347595722165469532142968116749463674553712567671434537590047082528573267805451059200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11877/8000))/(9/10) = (2401/2400) by norm_num,
    show ((477/200 : ℝ)+(11877/8000))/(9/10) = (10319/2400) by norm_num]
  linarith only [left114,right114]

private theorem left115 : conjugate Profile.B validB (14369/14400) ≤ (3777231233333843028661717651093695241562803155758660409/1553072093206304706517298904118920689647616000000000000) := by
  rw [conjugate_tail validB (v := (14369/14400)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right115 : conjugate Profile.B validB (61951/14400) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/77990274541211898706323662543098762054245206322165624736013903240466113797014366929931365638155776352115332424730013649705215634173228199487432010311651191657) := by
  apply (conjugate_log_upper validB (v := (61951/14400)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node115 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (23791/16000) ≤ (12884775073725055799046736321810220111250085275520869834823524533925645119332113606514049818486516951384143854793804946432067117456878268333631045632368394505479504093038848078159265043/4764675548942011767275828048316690230443420576137312967291728386731940586704480018202085648601346475550509654952887476510236873384329687059992589727213640135456303160331468800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(23791/16000))/(9/10) = (14369/14400) by norm_num,
    show ((477/200 : ℝ)+(23791/16000))/(9/10) = (61951/14400) by norm_num]
  linarith only [left115,right115]

private theorem left116 : conjugate Profile.B validB (3583/3600) ≤ (3783047585058896423742159860187408837170560774958660409/1549072951481157982727115867063287029301248000000000000) := by
  rw [conjugate_tail validB (v := (3583/3600)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right116 : conjugate Profile.B validB (15497/3600) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/78541262952359519043911658652650460306288414482989528578964617487390183020337303153728786954363288926383784329150676451283352975920307390515708695916351191657) := by
  apply (conjugate_log_upper validB (v := (15497/3600)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node116 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (5957/4000) ≤ (12995683697784920675074686688851402921427035783598810227586537274091903915516159635686191835569263333606415954913399274802442324218562616389937950851866243535285403697065603961859265043/4785981535069390996439460783240893938016553769305257349686197929239272273211818290941764383829705443096382322406881427766783938332034821616957403355415224563145176676263526400000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(5957/4000))/(9/10) = (3583/3600) by norm_num,
    show ((477/200 : ℝ)+(5957/4000))/(9/10) = (15497/3600) by norm_num]
  linarith only [left116,right116]

private theorem left117 : conjugate Profile.B validB (7129/7200) ≤ (3794680288509003213903044278374836028386076013358660409/1541074668030864535146749792952019708608512000000000000) := by
  rw [conjugate_tail validB (v := (7129/7200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right117 : conjugate Profile.B validB (31031/7200) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/79654942546070152799800574208413495800061547480493392419990589370288400758706995470777378158261357678359507418368365060183053981805524789960358317125751191657) := by
  apply (conjugate_log_upper validB (v := (31031/7200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node117 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (11951/8000) ≤ (1888611766596830192231135972095516596996076773458953410305486283559006672523701794241882571156572846701197763851944353213470087340403138756774495842292636620338779998176837961322752149/689826124869508525518879550782467195865142666294386647979968504862739761829539259254004383160891762399566559644703631867890196360507193522515092840840566195835835638303948800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(11951/8000))/(9/10) = (7129/7200) by norm_num,
    show ((477/200 : ℝ)+(11951/8000))/(9/10) = (31031/7200) by norm_num]
  linarith only [left117,right117]

private theorem left118 : conjugate Profile.B validB (197/200) ≤ (1268770997319703334687976232187421073200530417252886803/511025461526857029188794572946917462638592000000000000) := by
  rw [conjugate_tail validB (v := (197/200)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right118 : conjugate Profile.B validB (863/200) ≤ (20248022547606723719870336623335225736298496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/12312819666019429484576240317003619569563180187716612584920796313792339122367266316117697381931648938735631366389981854022899990590535208696205294670804937) := by
  apply (conjugate_log_upper validB (v := (863/200)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node118 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (2997/2000) ≤ (2049785099678403407608432017069467766103054406929234248497413485914253256038483613850097876594416453348739977904918602827655977505382074814250538806209065502900990812411999313619763/742544661598143353033018527466304031487859091766895775414021907741131812452448234831329568286578207750544615375369300491390408834397807960976605833114973438245250714828800000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(2997/2000))/(9/10) = (197/200) by norm_num,
    show ((477/200 : ℝ)+(2997/2000))/(9/10) = (863/200) by norm_num]
  linarith only [left118,right118]

private theorem left119 : conjugate Profile.B validB (3509/3600) ≤ (3829578398859323584385697532937117602032621728558660409/1517079817679984192405651570618217746530304000000000000) := by
  rw [conjugate_tail validB (v := (3509/3600)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right119 : conjugate Profile.B validB (15571/3600) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/83091604647194460995294516338505191188591686056507442646543490640529236819800265261775727429958326509827124502694220568875500100479999877399077180753951191657) := by
  apply (conjugate_log_upper validB (v := (15571/3600)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node119 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (6031/4000) ≤ (13916878896066437810429862164256839838483942337098705845280231198954990174502237913159848599898156315101416326661116926864647056441983335894500898180503313597613935514704651031459265043/4958688695618614702348328648378168807949933667420095660225453096346477298088217025631552859879577815119291428968819584894740272974845370937314789184588628436591273923719987200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(6031/4000))/(9/10) = (3509/3600) by norm_num,
    show ((477/200 : ℝ)+(6031/4000))/(9/10) = (15571/3600) by norm_num]
  linarith only [left119,right119]

end SpencerDiscrepancy.WallData.B
