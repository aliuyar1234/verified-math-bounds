import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch62
import MartonPFR.CommonCatalogData.Library
import MartonPFR.SharedCatalogData.Library
import MartonPFR.ResolvedData.Special0
import MartonPFR.ResolvedData.Special1
import MartonPFR.ResolvedData.Special2
import MartonPFR.ResolvedData.Special3
import MartonPFR.ResolvedData.Special4
import MartonPFR.ResolvedData.Special5
import MartonPFR.ResolvedData.Special6
import MartonPFR.ResolvedData.Special7
import MartonPFR.ResolvedData.Special8
import MartonPFR.ResolvedData.Special9
import MartonPFR.ResolvedData.Special10
import MartonPFR.ResolvedData.Special11
import MartonPFR.ResolvedData.Special12
import MartonPFR.ResolvedData.Special13
import MartonPFR.ResolvedData.Special14
import MartonPFR.ResolvedData.Special15
import MartonPFR.ResolvedData.Special16
import MartonPFR.ResolvedData.Special17
import MartonPFR.ResolvedData.Special18
import MartonPFR.ResolvedData.Special19
import MartonPFR.ResolvedData.Special21
import MartonPFR.ResolvedData.Special22
import MartonPFR.ResolvedData.Special23
import MartonPFR.ResolvedData.Special24
import MartonPFR.ResolvedData.Special25
import MartonPFR.ResolvedData.Special26
import MartonPFR.ResolvedData.Special27
import MartonPFR.ResolvedData.Special29
import MartonPFR.ResolvedData.Special30
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special68
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special97
import MartonPFR.ResolvedData.Special99
import MartonPFR.ResolvedData.Special100

open Convexity

namespace MartonPFR.Certificate.Klbranch62.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,142,50,85,784,239,98,105,275,379,3,26,19,5,135,71,68,69,229,30,111,9,283,284,210,27,28,8,22,44,440,645,639,446,447,448,449,450,451,452,453,426,459,558,458,405,457,460,252,119,62,110,490,462,274,61,536,533,561,557,538,20,186,128,368,455,692,427,531,546,155,70,156,72,18,12,29,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,60,481,699,38,646,502,47,501,91,112,14,15,84,16,113,122,90,123,124,77,761,762,396,45,491,492,493,693,466,694,130,139,140,141,25,117,138,412,403,413,143,144,108,406,129,158,4,498,454,702,46,227,49,145,390,226,500,224,160,154,503,486,504,80,505,540,196,350,166,165,171,172,173,37,508,474,475,509,510,867,868,869,860,861,518,526,527,190,514,515,731,732,178,553,554,407,642,520,665,666,667,220,221,530,295,499,532,534,535,537,488,539,541,542,543,222,544,545,547,816,548,167,550,571,681,529,56,151,152,401,402,516,517,24,7,17,551,415,416,230,232,408,278,862,392,555,684,104,695,696,559,242,261,254,257,565,566,248,461,251,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-300679922665791402066544463723781585330300348121481817867260566291850840710308719684128789376890977261728590830388516021396706566241497950680986625302764795089497599818625696019576609619088374291719251380064279505367203707626798257608503215040284549973623084786992078070383149245123433569477104817060189058472468158364544702543946980493952223612086827138220664822339392069071189066420574103518164162588443545244548345727954459382883525368645939288614879979143361537507149447652238497032728218713558931363121732905865595559280031003704401008408425725839013559870071490609466004789530502611482266991692147466708715866223872676119225561889603393320), (1,-167829082105023761512616020509438045743258779268283294558795540158666940853108642319887745010999329623613593997014774139134532556795905135067756307995934094314157867245917346720826525847368474575765091498560367075887048978832744247776978908632119707836422236100190450779578065877312373147485296792469990282617917834776237378258412621737413194454426216656664824721421113338700250111639438784260128796686647136271303006640366448959697489952322203658141324387702845306247463889675522338999989771142153849113213358783450647375585752809881474101465209670144811212849349700370544078422108336251750374747387635193507154860476830953055149336621255087508), (0,46810945876594276978272523375661627502636288162511876682131510826408398022148880019708305601726323293653520091618357609708858963652311404836010129643606040155208389014590948607189767113470431490014373141275233180014840622249938140238030212407748774929577703829488212851818667567862280491529427738063301918260755613098924424814430987727256393574273385131403484076372588943253919097077636239159350947295917862455873852804897204041210425522274114941662096797829187935703784371129267475543722564659911752655448546321015844380793330327240081075756919825152495997810705422168570590110226628991598038225743332772307669557598958994590081628977156754375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow3, specialRow352, specialRow708, specialRow4, specialRow5, specialRow528, specialRow7, specialRow8, specialRow356, specialRow1148, specialRow357, specialRow13, specialRow358, specialRow14, specialRow942, specialRow16, specialRow17, specialRow18, specialRow19, specialRow1238, specialRow2377, specialRow21, specialRow22, specialRow1755, specialRow943, specialRow638, specialRow639, specialRow995, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow40, specialRow42, specialRow1152, specialRow44, specialRow46, specialRow47, specialRow49, specialRow1602, specialRow370, specialRow52, specialRow535, specialRow2406, specialRow56, specialRow373, specialRow59, specialRow60, specialRow896, specialRow1153, specialRow2093, specialRow61, specialRow377, specialRow642, specialRow63, specialRow1717, specialRow845, specialRow2227, specialRow67, specialRow68, specialRow69, specialRow846, specialRow72, specialRow1664, specialRow73, specialRow74, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow76, specialRow77, specialRow2031, specialRow2407, specialRow2096, specialRow715, specialRow81, specialRow82, specialRow2168, specialRow951, specialRow548, specialRow391, specialRow87, specialRow2195, specialRow1116, specialRow394, specialRow395, specialRow95, specialRow646, specialRow719, specialRow97, specialRow552, specialRow776, specialRow99, specialRow100, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow109, specialRow110, specialRow111, specialRow398, specialRow114, specialRow115, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow399, specialRow2345, specialRow555, specialRow1044, specialRow1495, specialRow406, specialRow2170, specialRow723, specialRow1199, specialRow2378, specialRow1380, specialRow2098, specialRow783, specialRow1118, specialRow142, specialRow147, specialRow954, specialRow417, specialRow2228, specialRow2380, specialRow2408, specialRow419, specialRow154, specialRow156, specialRow426, specialRow791, specialRow2101, specialRow2102, specialRow1425, specialRow2409, specialRow574, specialRow162, specialRow163, specialRow165, specialRow436, specialRow166, specialRow437, specialRow578, specialRow167, specialRow442, specialRow446, specialRow1608, specialRow170, specialRow665, specialRow172, specialRow173, specialRow906, specialRow666, specialRow580, specialRow179, specialRow181, specialRow453, specialRow1202, specialRow667, specialRow189, specialRow456, specialRow192, specialRow668, specialRow960, specialRow194, specialRow582, specialRow583, specialRow195, specialRow460, specialRow463, specialRow196, specialRow585, specialRow588, specialRow961, specialRow468, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow2381, specialRow2382, specialRow2383, specialRow2384, specialRow2410, specialRow2386, specialRow2387, specialRow2388, specialRow2411, specialRow2390, specialRow2391, specialRow1644, specialRow2392, specialRow2393, specialRow2412, specialRow2395, specialRow2413, specialRow2397, specialRow2398, specialRow1652, specialRow1684, specialRow2399, specialRow2400, specialRow2414, specialRow2075, specialRow2402, specialRow2415, specialRow2404, specialRow2405, specialRow2079, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2338, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow2082, specialRow2083, specialRow317, specialRow2129, specialRow1626, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow2340, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow2086, specialRow2087, specialRow336, specialRow2341, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1661, specialRow1662, specialRow1663]

theorem innerChecked : inner.sharedCheck rows columns.size (resolvedTerms signedData) := by
  apply inner.checkedResolved
  decide +kernel

theorem innerAssembled {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (val : OrdinaryValues (homogeneous w F) τ meanings x) (shared : SharedValues w F τ sharedMeanings x)
    (cl : ClusterValues w F τ sharedMeanings x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ specialContext.diagonal.value specialContext.general.value specialContext.points) : sparseValue inner.target x≤0 :=
  inner.withResolved rowsChecked rowsSize nonpositive signedData innerChecked w F sym τ ha val shared cl obj h

end MartonPFR.Certificate.Klbranch62.R5
