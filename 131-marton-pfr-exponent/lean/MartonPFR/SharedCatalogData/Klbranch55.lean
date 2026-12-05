import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch55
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
import MartonPFR.ResolvedData.Special20
import MartonPFR.ResolvedData.Special21
import MartonPFR.ResolvedData.Special22
import MartonPFR.ResolvedData.Special23
import MartonPFR.ResolvedData.Special24
import MartonPFR.ResolvedData.Special25
import MartonPFR.ResolvedData.Special26
import MartonPFR.ResolvedData.Special27
import MartonPFR.ResolvedData.Special29
import MartonPFR.ResolvedData.Special30
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special79
import MartonPFR.ResolvedData.Special81
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special94
import MartonPFR.ResolvedData.Special95
import MartonPFR.ResolvedData.Special96

open Convexity

namespace MartonPFR.Certificate.Klbranch55.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,7,8,84,487,711,142,50,85,436,96,70,19,5,135,229,30,111,9,283,284,210,27,28,182,139,171,22,44,440,645,105,639,119,98,446,447,448,405,457,451,449,458,459,453,460,252,454,239,462,62,110,461,463,464,465,655,3,11,675,114,753,683,186,368,455,692,46,108,151,178,691,155,68,156,72,18,12,29,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,99,100,60,274,481,452,426,534,548,699,37,646,508,47,501,14,15,16,113,57,55,59,116,537,545,530,167,807,122,90,45,466,486,488,123,124,81,80,93,126,127,491,492,493,693,694,656,754,130,69,140,141,25,117,138,450,547,542,412,403,413,787,406,129,246,247,650,651,4,498,499,145,390,226,500,653,654,224,490,154,503,504,657,658,659,474,674,143,505,427,61,546,540,223,20,196,350,172,166,173,38,502,227,475,241,713,795,796,797,386,387,526,527,190,514,515,731,732,192,642,705,706,707,518,401,402,220,221,529,295,396,531,532,533,535,536,538,539,541,543,222,544,816,550,408,815,56,152,82,230,456,511,91,553,554,555,165,682,556,415,416,551,24,17,153,232,392,684,104,558,557,441,695,696,240,559,242,261,245,561,254,562,257,685,565,686,566,248,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,1,2], [(2,-60320018317004304518577842367631933647398052349265853431191403173600927597756150544686977711354736707245320524837260687929962696603460918911541177282278635425910527460191271649966477845274510296262373671094208462321805044284275858348568979844956671651950978469309936042039810352312680689492178191346823486148001383415090772111989582882483926190979149214412747972200091660331392717546921981704405558911170323335524805692004626633403068313034712296190768071088874456384642141333574858502169193380827232356067878214139732722766375342894422019105320346807239437425176305091920934706428903854702975029599354181211757121466226221863278518928919021893999547873008683754678175543345665232073825833855375032669315416912), (1,-1159921793288566528875399924283833796415179972879217957582994852139967374832929453210899583878912283967246353963965477743616485464973259627823402990309029864986380205004039310987701194645636385334447215759351962335049532985219837161610677655459376218209230632582785399054021749452992124327258648863299049426053720413502538708416203223117845554685201590946872431047539975424540758856685382993288603724806355257807508264277047784701439735803216825401689615141259551963036037440192597040541631603502825333796734678559055726973097122554033383889309677105213683423371395686012887646294697849925504440521547800779292615651210653689436961508694903698885935416272180959383589318741045212252099299487138574093174401334), (0,1034789876531373948204586495144133775637085605528985825060143322592481997842957536266508954849382617357111426669724457308238188388602256651056717858828355864177795694317234383824764418160717226233139984427280699026525819585289061956770083972578197698524996800641247006518834796435607679884265582750278186434485091238548046351903718507654877341108276929145415919233312360604823905285341948372790467505891703401030040617220537821306423713784113905133231956835668457838780033253923680284638035098098349390142500073055803062611881182135225668386606508082197411381505861811198269703246779985614931465662507884396380920935314632782569878135257171328462932515496604694045862048748244008002940148691060993588784832125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow1, specialRow1905, specialRow3, specialRow1147, specialRow4, specialRow528, specialRow7, specialRow8, specialRow1237, specialRow356, specialRow357, specialRow1754, specialRow13, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow22, specialRow23, specialRow767, specialRow768, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow38, specialRow368, specialRow41, specialRow42, specialRow1151, specialRow44, specialRow640, specialRow996, specialRow2225, specialRow1907, specialRow46, specialRow945, specialRow48, specialRow49, specialRow371, specialRow52, specialRow535, specialRow770, specialRow771, specialRow56, specialRow373, specialRow2226, specialRow59, specialRow375, specialRow896, specialRow2093, specialRow376, specialRow61, specialRow538, specialRow63, specialRow378, specialRow845, specialRow2132, specialRow67, specialRow68, specialRow381, specialRow382, specialRow69, specialRow846, specialRow541, specialRow72, specialRow384, specialRow950, specialRow74, specialRow1491, specialRow386, specialRow713, specialRow2028, specialRow545, specialRow387, specialRow644, specialRow76, specialRow77, specialRow78, specialRow2031, specialRow715, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow2256, specialRow389, specialRow83, specialRow391, specialRow774, specialRow2195, specialRow89, specialRow94, specialRow95, specialRow646, specialRow96, specialRow552, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow106, specialRow107, specialRow109, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow120, specialRow399, specialRow400, specialRow401, specialRow2040, specialRow780, specialRow1081, specialRow2284, specialRow1495, specialRow1496, specialRow130, specialRow650, specialRow1378, specialRow2170, specialRow1244, specialRow410, specialRow133, specialRow654, specialRow565, specialRow2285, specialRow417, specialRow418, specialRow567, specialRow568, specialRow1383, specialRow569, specialRow1833, specialRow2286, specialRow420, specialRow2287, specialRow421, specialRow154, specialRow423, specialRow156, specialRow790, specialRow1425, specialRow428, specialRow429, specialRow574, specialRow163, specialRow434, specialRow2138, specialRow165, specialRow436, specialRow437, specialRow438, specialRow440, specialRow577, specialRow662, specialRow578, specialRow441, specialRow442, specialRow446, specialRow1427, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow580, specialRow451, specialRow175, specialRow177, specialRow179, specialRow180, specialRow452, specialRow181, specialRow581, specialRow453, specialRow184, specialRow726, specialRow667, specialRow187, specialRow189, specialRow455, specialRow456, specialRow190, specialRow192, specialRow668, specialRow582, specialRow458, specialRow583, specialRow195, specialRow462, specialRow463, specialRow196, specialRow1957, specialRow465, specialRow466, specialRow1005, specialRow1161, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow471, specialRow2259, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow479, specialRow2288, specialRow2289, specialRow278, specialRow2290, specialRow2291, specialRow2292, specialRow2293, specialRow2294, specialRow2295, specialRow2296, specialRow489, specialRow2297, specialRow2298, specialRow2299, specialRow2300, specialRow2301, specialRow2302, specialRow2303, specialRow497, specialRow2304, specialRow2305, specialRow2306, specialRow2075, specialRow2307, specialRow2308, specialRow2309, specialRow2310, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow318, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow937, specialRow515, specialRow333, specialRow517, specialRow334, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow2283, specialRow343, specialRow520, specialRow344, specialRow521, specialRow759, specialRow346, specialRow2311, specialRow347, specialRow525, specialRow349]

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

end MartonPFR.Certificate.Klbranch55.R5
