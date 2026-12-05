import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch52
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
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special92

open Convexity

namespace MartonPFR.Certificate.Klbranch52.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,47,3,817,10,9,275,407,520,26,142,50,85,105,379,19,5,135,229,30,111,283,284,210,27,28,8,29,18,526,44,821,22,440,645,639,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,462,62,110,461,463,464,465,396,130,223,655,11,675,114,753,683,20,186,128,368,455,692,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,822,555,101,102,66,103,60,274,481,454,793,794,699,37,646,508,501,14,15,84,16,113,57,55,59,116,807,122,90,123,124,81,80,93,126,127,45,491,492,493,693,466,694,656,754,25,117,138,412,403,413,406,129,158,4,498,227,49,145,390,226,500,224,490,56,152,153,154,38,502,503,486,504,505,144,143,171,139,172,141,196,350,165,166,809,167,173,474,475,509,510,408,682,860,861,518,514,515,705,706,707,721,722,6,553,554,642,389,391,818,401,402,220,221,529,530,295,499,531,532,533,534,535,536,537,488,538,539,540,541,542,543,222,487,544,545,546,547,816,548,550,681,551,780,781,91,17,82,823,190,98,702,24,7,181,556,119,230,803,804,805,104,208,528,814,819,820,232,415,392,416,824,825,802,239,96,684,557,558,441,695,696,559,697,61,242,261,245,561,562,257,685,565,686,566,149,248,427,251,160,572,573,574,575,568,580,581,582,782,632,631,589,590,591,592,571,570,578,579,445,593,594,757,758,585,584,588,587,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1], [(2,-100883357536539832253920354383168805773844948186914872764491919487346143321003915907197040441106024070155405702606288731299539962768094873877985316616080831584558340828851631578668801915995540205533383802749516616791271109595747471684829777060671269129149576323594299385033422651070418577262930639566013288698933763240054863011316454207283095346096518818818090879085294358976391865637580074571624174741097896566851452110800184317855388082896863850879146077597019474828295375770091383147527686453236730513886916847097761523215722318674166305611264535401048194687737148298660485876090261674766568075386709237992609465726109263768732410465519755416366042582440843382755965018259183995038584146974), (1,-39417699138477349424962871764232934099919677853949640561810378440648130994406610558393357071294130001221777602390620481498585432027213587645060216806885660494661582121204700609902995358767688105443508844351057750835902091575591059252100735713265140625347204934905304433524737520615168255727548394662219012321882342374223888922444410012423815429440575975744312795131130515009132560416352439287680236980367256248764978690761656630723153783926393402330650698062069072012291970967913700510913037543390232974846673094647096039853280108978830514790206764219760685974597123511735744620978383079115546059751020328672188498049983403129216045091817555284047729279092995266023694899889473246204564888495), (0,13709231670216136725381254925272684561001165254714840844488021563547987133313240135378191704314320318988660897980415834770764840994228228833874503510574635550707960639555060925934866310834911548690861785875359435274514013145703817227923154148310104792147909011607358914712165959940805416825908401879100452817081734511159232657109457977394735028356738937463273790412546471934511216789567454179049017568862127978143221918888457326878671836990899072048617936741874545465059441232410853026679638484449046292051433884205628367247796891474504289483252722294004977274703591507331061590847536361160755273142916525858064122234912093206544917632535268258474582297350486938052240418610811464479122662500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1488, specialRow2166, specialRow3, specialRow708, specialRow4, specialRow528, specialRow7, specialRow8, specialRow355, specialRow1715, specialRow357, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow21, specialRow22, specialRow23, specialRow360, specialRow362, specialRow767, specialRow638, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow1716, specialRow367, specialRow38, specialRow532, specialRow41, specialRow42, specialRow44, specialRow640, specialRow46, specialRow945, specialRow49, specialRow371, specialRow52, specialRow535, specialRow770, specialRow373, specialRow59, specialRow896, specialRow1153, specialRow2093, specialRow61, specialRow642, specialRow63, specialRow1717, specialRow845, specialRow2132, specialRow1419, specialRow67, specialRow380, specialRow68, specialRow1242, specialRow69, specialRow949, specialRow2194, specialRow72, specialRow73, specialRow384, specialRow1154, specialRow950, specialRow1351, specialRow386, specialRow544, specialRow75, specialRow387, specialRow644, specialRow1420, specialRow2030, specialRow76, specialRow77, specialRow79, specialRow2031, specialRow546, specialRow2096, specialRow81, specialRow82, specialRow951, specialRow83, specialRow1376, specialRow548, specialRow391, specialRow2035, specialRow2195, specialRow392, specialRow89, specialRow1493, specialRow395, specialRow94, specialRow95, specialRow96, specialRow97, specialRow552, specialRow776, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow108, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow2196, specialRow114, specialRow115, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow120, specialRow399, specialRow401, specialRow555, specialRow126, specialRow127, specialRow1082, specialRow1496, specialRow406, specialRow1719, specialRow560, specialRow410, specialRow133, specialRow1380, specialRow2098, specialRow783, specialRow414, specialRow1868, specialRow565, specialRow1003, specialRow147, specialRow419, specialRow787, specialRow1157, specialRow655, specialRow1497, specialRow420, specialRow1498, specialRow1499, specialRow154, specialRow423, specialRow156, specialRow1384, specialRow426, specialRow1425, specialRow792, specialRow1721, specialRow1722, specialRow2197, specialRow162, specialRow793, specialRow163, specialRow434, specialRow2138, specialRow165, specialRow1426, specialRow2198, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow442, specialRow905, specialRow446, specialRow663, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow906, specialRow580, specialRow175, specialRow180, specialRow452, specialRow181, specialRow581, specialRow453, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow796, specialRow582, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow196, specialRow197, specialRow198, specialRow1005, specialRow204, specialRow206, specialRow207, specialRow210, specialRow2199, specialRow1161, specialRow212, specialRow214, specialRow215, specialRow730, specialRow218, specialRow219, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1462, specialRow1463, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow223, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow800, specialRow592, specialRow593, specialRow1570, specialRow2200, specialRow2201, specialRow1573, specialRow2202, specialRow2203, specialRow2204, specialRow2205, specialRow2206, specialRow2207, specialRow2208, specialRow1581, specialRow2209, specialRow2210, specialRow2211, specialRow2212, specialRow2213, specialRow2214, specialRow2215, specialRow1589, specialRow2216, specialRow2217, specialRow2218, specialRow2075, specialRow2219, specialRow2220, specialRow2221, specialRow2222, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow1110, specialRow2082, specialRow699, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow515, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow2002, specialRow344, specialRow345, specialRow625, specialRow1597, specialRow2223, specialRow1566, specialRow1599, specialRow1600, specialRow1601]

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

end MartonPFR.Certificate.Klbranch52.R5
