import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch48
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
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87

open Convexity

namespace MartonPFR.Certificate.Klbranch48.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,278,26,829,520,275,519,427,7,8,102,104,44,528,527,526,9,19,130,142,50,85,784,239,98,105,379,5,135,283,284,210,182,139,171,84,69,441,442,645,22,639,675,655,830,443,444,445,446,447,448,449,450,451,452,453,426,459,558,458,405,457,460,252,454,462,62,110,56,831,832,461,463,464,465,294,295,559,45,477,774,479,455,160,692,11,114,753,683,186,368,224,46,108,151,178,691,155,68,70,156,72,111,30,172,470,18,12,29,73,35,471,120,86,473,88,47,474,395,475,227,39,380,381,382,775,478,480,101,66,103,557,833,834,60,274,481,482,483,25,117,484,699,37,646,508,501,835,6,14,15,16,113,656,657,658,801,57,55,59,116,42,485,122,90,466,486,487,488,123,124,489,406,490,809,74,81,80,93,126,127,491,492,493,129,693,694,223,131,132,64,133,754,140,141,138,412,403,413,246,247,650,651,4,498,499,702,145,390,226,500,378,13,836,837,838,152,153,154,38,502,503,504,787,674,143,505,20,506,507,196,350,166,167,173,175,331,839,174,176,177,241,713,509,510,408,840,841,386,387,514,515,842,843,705,706,707,213,181,844,826,845,518,553,554,146,788,789,392,393,82,846,847,220,221,28,848,529,530,396,531,532,533,534,535,536,537,538,539,540,541,542,543,222,544,545,546,547,548,550,24,17,551,91,61,552,401,402,849,850,190,165,851,852,229,682,556,853,854,855,856,119,230,857,858,232,147,555,415,416,684,695,696,240,685,697,698,242,261,245,96,562,257,136,565,686,566,248,561,149,251,687,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,782,632,631,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,255,254,258,422,688,256,260,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1], [(2,-121631704193824653833309672759455836297764078282337343031804176179888690972148083020819766531858309716025377405071612218774368062011221557673974998152987609876534349524647670780994377038221925346167315336090819523703228462468416244332836343938606408446208398110621505439706138484992304911176251077579898464658553702134526172575018275499201556937144896385433162804806877374409128141349650911449947547032038632888299552418478443532230869612212037153891328053228650314180217825549844706058821488043267132516025955387984184723332777747318402969955603349249500963814024680028334639097205819108040377495799759511751475814942123075735415323246133670505694725149988150793298283061065952304874412913719819099082), (1,-7619009733494259556893135261157132315862143452324779874235294196110374347525210090422753183739823319099591449359844185151549302614268666506197570828017315506980873933663913619341422885225400265743017601969512971284710096094192141885856382350165430953398569269852176528977369324296054593231074339882482147866072083381965094189656545211707561274223347887110667729409495533362593441527276877736638371127415505794383193481939565938351935694527029629604124798941683154870644920899435682622555723089629419583486379553673031145017946394462351026702101754259290147554083902896653320586130147909853837097989013138647388335436083044906175841851033255641521383165749708902851676054932720873485553735200871573704), (0,5682034085747676252862998981867707824372190728080618120350743017863541213423862333242396436414097596548299253718728151948472844144830783993129849604192102051645100256004706922896086573818690612254110892970248251772391653910170845495111239163184732906562110254052538559410086786266959580741637630740323153048035779418220777717006181273044608475712476760314126276851705336715916167235665405465377243698732871130051613978480753508701890376468328586985567872044489864479919669147433896025346867000017005219602180509524246762741665768006032990960124980562237439686471387741488241406130872937948517564445416082991665206938447334604610619975981982869392453148213319166403648198372439427599188425632946422000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow2006, specialRow2007, specialRow1, specialRow835, specialRow2, specialRow3, specialRow352, specialRow708, specialRow4, specialRow7, specialRow1237, specialRow2008, specialRow357, specialRow2009, specialRow11, specialRow12, specialRow13, specialRow358, specialRow14, specialRow942, specialRow16, specialRow17, specialRow19, specialRow637, specialRow21, specialRow22, specialRow2010, specialRow2011, specialRow23, specialRow24, specialRow363, specialRow889, specialRow767, specialRow26, specialRow27, specialRow364, specialRow29, specialRow2012, specialRow30, specialRow31, specialRow32, specialRow33, specialRow34, specialRow35, specialRow36, specialRow37, specialRow367, specialRow2013, specialRow38, specialRow2014, specialRow39, specialRow41, specialRow42, specialRow2015, specialRow44, specialRow2016, specialRow640, specialRow2017, specialRow47, specialRow48, specialRow49, specialRow50, specialRow51, specialRow2018, specialRow371, specialRow52, specialRow641, specialRow535, specialRow2019, specialRow53, specialRow54, specialRow770, specialRow56, specialRow58, specialRow59, specialRow376, specialRow61, specialRow538, specialRow377, specialRow63, specialRow65, specialRow66, specialRow2020, specialRow2021, specialRow2022, specialRow2023, specialRow1419, specialRow67, specialRow2024, specialRow380, specialRow68, specialRow382, specialRow69, specialRow70, specialRow71, specialRow72, specialRow384, specialRow2025, specialRow2026, specialRow2027, specialRow712, specialRow713, specialRow544, specialRow75, specialRow2028, specialRow644, specialRow1420, specialRow2029, specialRow2030, specialRow77, specialRow78, specialRow2031, specialRow388, specialRow82, specialRow2032, specialRow83, specialRow716, specialRow773, specialRow2033, specialRow2034, specialRow548, specialRow774, specialRow2035, specialRow393, specialRow89, specialRow91, specialRow549, specialRow2036, specialRow95, specialRow775, specialRow2037, specialRow96, specialRow97, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow106, specialRow107, specialRow108, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow2038, specialRow114, specialRow115, specialRow117, specialRow118, specialRow119, specialRow120, specialRow720, specialRow2039, specialRow124, specialRow1377, specialRow125, specialRow126, specialRow2040, specialRow559, specialRow1082, specialRow130, specialRow2041, specialRow131, specialRow2042, specialRow2043, specialRow2044, specialRow2045, specialRow723, specialRow2046, specialRow133, specialRow134, specialRow2047, specialRow138, specialRow1001, specialRow2048, specialRow140, specialRow654, specialRow565, specialRow416, specialRow145, specialRow146, specialRow147, specialRow418, specialRow567, specialRow2049, specialRow419, specialRow2050, specialRow2051, specialRow420, specialRow153, specialRow2052, specialRow156, specialRow157, specialRow790, specialRow2053, specialRow160, specialRow958, specialRow2054, specialRow2055, specialRow2056, specialRow2057, specialRow2058, specialRow724, specialRow574, specialRow2059, specialRow162, specialRow163, specialRow164, specialRow165, specialRow436, specialRow1426, specialRow437, specialRow440, specialRow577, specialRow578, specialRow441, specialRow442, specialRow446, specialRow794, specialRow665, specialRow448, specialRow173, specialRow666, specialRow579, specialRow1160, specialRow180, specialRow181, specialRow581, specialRow1048, specialRow184, specialRow726, specialRow187, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow194, specialRow582, specialRow728, specialRow458, specialRow583, specialRow459, specialRow462, specialRow584, specialRow196, specialRow197, specialRow465, specialRow466, specialRow199, specialRow201, specialRow203, specialRow204, specialRow205, specialRow206, specialRow207, specialRow208, specialRow209, specialRow210, specialRow211, specialRow1161, specialRow212, specialRow213, specialRow214, specialRow215, specialRow216, specialRow217, specialRow2060, specialRow219, specialRow220, specialRow221, specialRow222, specialRow223, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow471, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow800, specialRow593, specialRow802, specialRow2061, specialRow2062, specialRow805, specialRow806, specialRow2063, specialRow808, specialRow2064, specialRow2065, specialRow810, specialRow2066, specialRow2067, specialRow813, specialRow2068, specialRow2069, specialRow816, specialRow2070, specialRow818, specialRow2071, specialRow2072, specialRow821, specialRow2073, specialRow2074, specialRow824, specialRow2075, specialRow2076, specialRow826, specialRow2077, specialRow2078, specialRow697, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow318, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow515, specialRow333, specialRow517, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow2089, specialRow762, specialRow832, specialRow2090]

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

end MartonPFR.Certificate.Klbranch48.R5
