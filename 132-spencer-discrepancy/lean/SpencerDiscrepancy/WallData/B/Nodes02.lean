import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left16 : conjugate Profile.B validB (1871/720) ≤ (25664188063948724672694487583901310725959015393365109/180368414587322357210471311046627786898455612109375000) := by
  let k : Knot := ⟨241677970052153419917966279057748483615782773509324800000000000000000, 735476573390227704911269277048651024604824801175371272767406080000000, 1962458355111758489875286545803471926620248523987218682362664859992064⟩
  let c : Step := ⟨1182081972943333673170612661061983904377309227915803183963912444388560, ⟨241872088903600932705048982896349084807442036781219840000000000000000, 735980998971694343438542103742750127474245830737969400579620864000000, 1962154492076213259940463319218142055099457166910919558723737499992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 21) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (1871/720)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right16 : conjugate Profile.B validB (389/144) ≤ (6899995359622321819454042686801639545598501818762799/61291765709562128382046313347194258796806225732421875) := by
  let k : Knot := ⟨196060039961987914953530876986607203575855904613990400000000000000000, 614647152637684605643202551584437303765868458138078180896931840000000, 2040198192849128474730994868306602485906384227324714996145264539992064⟩
  let c : Step := ⟨1405909234458685526783734758002292006798351043754392674070224607466955, ⟨196254158813435427740613580825207804767515167885885440000000000000000, 615171554432319220242096569244632766922291144497026035429146624000000, 2039836793337536256456475740245181823020938171601987875597916059992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 42) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (389/144)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node16 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/800) ≤ (1511814966755759310493458088103880525487192822635464185871537249/5338668656644958183836269247029439183836014107290298501992187500) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/800))/(9/10) = (1871/720) by norm_num,
    show ((477/200 : ℝ)+(37/800))/(9/10) = (389/144) by norm_num]
  linarith only [left16,right16]

private theorem left17 : conjugate Profile.B validB (18673/7200) ≤ (25742729452505105158292999647378177270199088216958859/178842089962506352310679765554244493513763056347656250) := by
  let k : Knot := ⟨244201515120971086150041428959556299107353196043960320000000000000000, 742028029959418755334023127395393639888227704438766400566198272000000, 1958523619947467529007249599202507129444886014169445608995624859992064⟩
  let c : Step := ⟨1172078886604838395520830905798893055834660233058994365686535086545740, ⟨244395633972418598937124132798156900299012459315855360000000000000000, 742531444418199701571967480882004318144881394867840806138413056000000, 1958222328280278478127795377239133069087378268127341688467691419992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 34) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (18673/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right17 : conjugate Profile.B validB (19487/7200) ≤ (24075245231284448834714933592934120379930053567427609/216410059740074580564812880634350395496784513476562500) := by
  let k : Knot := ⟨194021792021789030689162486681300891063433640259092480000000000000000, 609135307770450025704769473223382105648286494982435045908676608000000, 2044011090929660193079454729230944839054598297400928545039390619992064⟩
  let c : Step := ⟨1418288401367988838062771407988126113147496738719095897234510260877560, ⟨194118851447512787082703838600601191659263271895040000000000000000000, 609398010245096677656724360394685075249711998316044074614784000000000, 2043828800095021549944996932059749634823793514668760096146134939992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 31) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (19487/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node17 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (407/8000) ≤ (25235872764229620865725199935200579214673010095223999707023013/89001685883324697791580735523812780165233445237012017824218750) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(407/8000))/(9/10) = (18673/7200) by norm_num,
    show ((477/200 : ℝ)+(407/8000))/(9/10) = (19487/7200) by norm_num]
  linarith only [left17,right17]

private theorem left18 : conjugate Profile.B validB (1553/600) ≤ (2869297113544167739207069093987610019303821043655151/19705135540085310808782086023945175314066336230468750) := by
  let k : Knot := ⟨246725060189788752382116578861364114598923618578595840000000000000000, 748566393158597269422852633461238239841354213604456568364990464000000, 1954622003074135569619762660493541306375936414945375132806748059992064⟩
  let c : Step := ⟨1162275390326536342840945444436029525091092458697478718604428657532740, ⟨246919179041236265169199282699964715790582881850490880000000000000000, 749068805001403255872021993437973415999435019672393617137205248000000, 1954323231469181004764976973115415695537003180229082814374942619992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 47) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (1553/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right18 : conjugate Profile.B validB (1627/600) ≤ (296331413310754195542101345655030906607548395892239/2695529821070090907645265750042833752463477246093750) := by
  let k : Knot := ⟨191983544081590146424794096375994578551011375904194560000000000000000, 603613127190180614655976404547288570281675101992527826440421376000000, 2047857003452426903942365042187661528254115980105309924270479259992064⟩
  let c : Step := ⟨1430923005676897464891476067129871627591436942541793810028511414181140, ⟨192080603507313902818335448295294879146841007540142080000000000000000, 603876323870794897368172548849938641135800971960159193706528768000000, 2047673088707896183526652957593242443270346657353022584121661339992064⟩⟩
  have hm : InCell k c Cells.B.Block031.start Cells.B.Block031.steps := mem_of_lookup (i := 10) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift31 hm) (v := (1627/600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node18 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (111/2000) ≤ (14046116427988139605813861351872426794702421916402947392994026/49468602588920011707167815971418219303045962006024928623046875) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(111/2000))/(9/10) = (1553/600) by norm_num,
    show ((477/200 : ℝ)+(111/2000))/(9/10) = (1627/600) by norm_num]
  linarith only [left18,right18]

private theorem left19 : conjugate Profile.B validB (18599/7200) ≤ (3700998714843143984135262572998711820892365945279837/25125701002733561531099573221338702405897814746093750) := by
  let k : Knot := ⟨249248605258606418614191728763171930090494041113231360000000000000000, 755091772556105938630615156352564837032913648486525810723782656000000, 1950752846647543839366101891465571667008135252053775968322918299992064⟩
  let c : Step := ⟨1152665603708656106032656848802851829944245414801028241528239188060620, ⟨249442724110053931401274432601772531282153304385126400000000000000000, 755593190120738192368486139276635221181409237560419365095997440000000, 1950456545310302925701860191077223289044039742783335674658887579992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 60) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (18599/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right19 : conjugate Profile.B validB (19561/7200) ≤ (23932799889896399120984663851671992092791854817583859/220305833442685368478542262756483463995274755957031250) := by
  let k : Knot := ⟨189945296141391262160425706070688266038589111549296640000000000000000, 598080519731129833563032227851053733889546584833719671292166144000000, 2051737387462227661336418697984325180013671457225795136016291739992064⟩
  let c : Step := ⟨1443820165757332197246318895084815145472621690098343631461542646139420, ⟨190042355567115018553967057989988566634418743185244160000000000000000, 598344215046120205112208763608548348700083662966244038238273536000000, 2051551815061839878998411335638614624916707078790175012824749979992064⟩⟩
  have hm : InCell k c Cells.B.Block030.start Cells.B.Block030.steps := mem_of_lookup (i := 117) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift30 hm) (v := (19561/7200)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node19 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (481/8000) ≤ (380075257434377468397742976734120603777948365085121418408631466/1336547922466389435639303526406146686707280731878760510478515625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(481/8000))/(9/10) = (18599/7200) by norm_num,
    show ((477/200 : ℝ)+(481/8000))/(9/10) = (19561/7200) by norm_num]
  linarith only [left19,right19]

private theorem left20 : conjugate Profile.B validB (9281/3600) ≤ (25992651195087597262533362355497309680155203088208859/174442289528712199804047814095435099175143954785156250) := by
  let k : Knot := ⟨251772150327424084846266878664979745582064463647866880000000000000000, 761604275554384433905719039300025555544260489803976464922574848000000, 1946915512113648203769584310086681329919881500429044904597329819992064⟩
  let c : Step := ⟨1143243878051728415034223768171346148443123828821486495152109601113740, ⟨251966269178871597633349582503580346773723726919761920000000000000000, 762104707014685705422942979212847381456638898538898412254789632000000, 1946621632701640664479316761992804568057837508380380020903188379992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 73) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (9281/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right20 : conjugate Profile.B validB (9799/3600) ≤ (3409306566245231743326305585348515277296945350123587/31759297386103704630044141551082504878423544531250000) := by
  let k : Knot := ⟨187907048201192377896057315765381953526166847194398720000000000000000, 592537391384084414278927232756984588729805850379927201263910912000000, 2055652963296536091469156329759856032090567289509902258698393499992064⟩
  let c : Step := ⟨1456988192724780242310228892603225595837069454081443659530270342030240, ⟨188004107626916134289598667684682254121996478830346240000000000000000, 592801589854374759119450399461612174500187863339660436050018304000000, 2055465698426108982161485441573091666413322555620655853138810779992064⟩⟩
  have hm : InCell k c Cells.B.Block030.start Cells.B.Block030.steps := mem_of_lookup (i := 96) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift30 hm) (v := (9799/3600)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node20 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (259/4000) ≤ (127009725068611615574513614180697200606069834146262247245323539/445904402468566302184803654239089921899164835973807493203125000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(259/4000))/(9/10) = (9281/3600) by norm_num,
    show ((477/200 : ℝ)+(259/4000))/(9/10) = (9799/3600) by norm_num]
  linarith only [left20,right20]

private theorem left21 : conjugate Profile.B validB (2311/900) ≤ (52341783542292390508958047469264197152874533458995843/343299718951572810543033496464330108105649039013671875) := by
  let k : Knot := ⟨256819240465059417310417178468595376565205308717137920000000000000000, 774591071510157640786746516210682571206308247927603011080159232000000, 1939333846456026031265995089584730085313933775662556332062873499992064⟩
  let c : Step := ⟨1124943106079977705198965767981997306698909871539477747276606410471245, ⟨257013359316506930097499882307195977756864571989032960000000000000000, 775089554651091227708806708157601840153084245133929256652374016000000, 1939044671394690815283322755226477934058693910046298578809722779992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 99) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (2311/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right21 : conjugate Profile.B validB (2459/900) ≤ (47453178283994030161741310223678739781074669746183343/452724184044712209822854313278804494471929771240234375) := by
  let k : Knot := ⟨183927611746518365760861887074069629097151950120550400000000000000000, 581684404779501379224439051752288879329290680972689046073507840000000, 2063401928696142396661890526978624245729266982523879167722198939992064⟩
  let c : Step := ⟨1483511117784003521088398688719601837190242451370733667418824545738825, ⟨184024671172242122154403238993369929692981581756497920000000000000000, 581949598995549767984384382146822879546686979705533576859615232000000, 2063211254867324708556671998651086210892881623918878361905469339992064⟩⟩
  have hm : InCell k c Cells.B.Block030.start Cells.B.Block030.steps := mem_of_lookup (i := 55) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift30 hm) (v := (2459/900)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node21 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/500) ≤ (6130264342833513376498674548237279052941669875011649026504372548/21444180039246908597541881170000476790868415756611670663134765625) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/500))/(9/10) = (2311/900) by norm_num,
    show ((477/200 : ℝ)+(37/500))/(9/10) = (2459/900) by norm_num]
  linarith only [left21,right21]

private theorem left22 : conjugate Profile.B validB (1023/400) ≤ (2926931444300286298435147513003609190405685939983276/18762371896885514155335055466097219007083702392578125) := by
  let k : Knot := ⟨262060449454142262561650182110811608740005417058304000000000000000000, 788024164932730524782636601603780952503726487391380888249958400000000, 1931587607604258912107231685207327203236031429456109425576581019992064⟩
  let c : Step := ⟨1106668009237648527717357456350233842624428316422077867893397223397750, ⟨262254568305589775348732885949412209931664680330199040000000000000000, 788520657448674454541005105300326300136426858166684767102173184000000, 1931303130293611464539140090347251432865998873809498409716357019992064⟩⟩
  have hm : InCell k c Cells.B.Block033.start Cells.B.Block033.steps := mem_of_lookup (i := 126) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift33 hm) (v := (1023/400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right22 : conjugate Profile.B validB (1097/400) ≤ (5241533126341443499714071422928794313502309492075927/51217145545155687984897934392263356469587754443359375) := by
  let k : Knot := ⟨180045234717568110019207810302057605263966684682649600000000000000000, 571056418298139721461171496692703942837337157044672596709212160000000, 2071099463821335221012453620499274815109846003054661737092945819992064⟩
  let c : Step := ⟨1510480039805124038054274021975269375998288594658565222752767851347145, ⟨180142294143291866412749162221357905859796316318597120000000000000000, 571322601645993443540571099476476116449208362615308666695319552000000, 2070905323710695166802638763125987233715118813515664927400335259992064⟩⟩
  have hm : InCell k c Cells.B.Block030.start Cells.B.Block030.steps := mem_of_lookup (i := 15) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift30 hm) (v := (1097/400)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node22 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (333/4000) ≤ (342528116264655998698598260037543747290541198202582547659139246/1193295278474157474281646125327960921442171279926956392333984375) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(333/4000))/(9/10) = (1023/400) by norm_num,
    show ((477/200 : ℝ)+(333/4000))/(9/10) = (1097/400) by norm_num]
  linarith only [left22,right22]

private theorem left23 : conjugate Profile.B validB (917/360) ≤ (26507690049634673336264644397715101445560709022427609/166082529401615577507697121694766800262574106445312500) := by
  let k : Knot := ⟨267495777294672620599965889591628442106464788671365120000000000000000, 801898463807967336069048250053994981636693054086944395311972352000000, 1923685880503020568165010736692444893763109373912899305639188379992064⟩
  let c : Step := ⟨1088456448850330064422449855781844531349729460669276840844457704367000, ⟨267689896146120133387048593430229043298124051943260160000000000000000, 802392925727401881329953644424680122609078012236532910324187136000000, 1923406084610538670381868893112809043654391938381803075702036379992064⟩⟩
  have hm : InCell k c Cells.B.Block034.start Cells.B.Block034.steps := mem_of_lookup (i := 26) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift34 hm) (v := (917/360)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right23 : conjugate Profile.B validB (991/360) ≤ (478708785275451696715639654882531883434932279560066/4791175523606818986408605896375680095998307958984375) := by
  let k : Knot := ⟨176162857688617854277553733530045581430781419244748800000000000000000, 560388496047326605796720058326262253444400868899887881104916480000000, 2078938647719292636064404253975876282871697659869399067042191259992064⟩
  let c : Step := ⟨1538598369356575580041539657118045065061818578240811124000248096074130, ⟨176259917114341610671095085449345882026611050880696320000000000000000, 560655686723431391898772727825584871294905932899039074291023872000000, 2078740893594917692254441805698040536041815321904314931504158619992064⟩⟩
  have hm : InCell k c Cells.B.Block029.start Cells.B.Block029.steps := mem_of_lookup (i := 103) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell validB (lift29 hm) (v := (991/360)) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]) (by norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [k,c,Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

theorem node23 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (37/400) ≤ (1758832606561438650308991683213415361099364094461869646564719/6099522377981129320280655601418282511480177746085382324218750) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(37/400))/(9/10) = (917/360) by norm_num,
    show ((477/200 : ℝ)+(37/400))/(9/10) = (991/360) by norm_num]
  linarith only [left23,right23]

end SpencerDiscrepancy.WallData.B
