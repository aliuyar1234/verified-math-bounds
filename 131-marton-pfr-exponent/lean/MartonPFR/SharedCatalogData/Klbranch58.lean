import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch58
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
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special80
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special95
import MartonPFR.ResolvedData.Special97
import MartonPFR.ResolvedData.Special98

open Convexity

namespace MartonPFR.Certificate.Klbranch58.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,7,8,142,50,85,105,379,3,643,119,96,436,70,24,15,25,19,9,283,284,210,27,28,29,18,30,22,44,440,645,639,446,447,448,452,453,426,459,558,458,405,457,451,449,239,98,454,460,252,450,62,5,110,224,462,655,11,675,114,753,683,396,135,455,692,46,108,151,178,691,155,68,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,100,60,274,481,699,38,646,502,47,501,14,84,16,113,57,55,59,116,537,545,530,807,122,90,123,124,490,81,80,93,126,127,539,532,45,491,492,493,693,466,694,131,132,64,133,656,754,487,130,69,139,140,141,117,138,412,403,413,111,143,144,406,158,246,247,650,651,4,498,227,49,129,145,390,226,500,154,91,157,503,486,504,505,427,61,546,540,547,534,415,392,186,816,368,20,196,350,171,172,166,173,37,508,474,475,241,713,509,510,795,796,797,461,464,386,387,526,527,190,514,515,731,732,518,212,220,221,295,499,531,533,535,536,488,538,541,542,543,222,544,548,167,550,571,681,557,529,408,230,401,402,553,554,555,416,551,17,153,232,229,82,642,278,862,684,441,695,696,559,242,261,254,257,685,563,565,686,104,566,256,248,561,251,570,578,579,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1], [(2,-321405563466237704232080997143192768109987447137531787138223383865721671844522097960201586327176769021604421811416382297917136889844381444497180901925383524606831299336423826611507295616676246987879649978223505903786670499784743782766710166226874311442024123486808372003844636978598595670893135263563319084212514745277146553632170721431443207096721003603953700478767969630963062454697933348631804349234372379299551346426975462153679862883194827416224426334147436134919641655679774194253768083420888877304711860505072274480195727032659146105724052467824817573504213390929913599274522491959448658146566275575942580148873870039245666528417536221609552007857311015475447821820053641507853172510425592), (1,-248175617436155629248062079928556928033406237218494697954978726566107797027200647419642145618367320707419253625565014004498483320484371608649258138833869563312798626357307368042141518287921896310670073475433755865658593785376575168661418865341447765046325865007540296414272684574692393741372464113921976568634569800163724168219909222913809698866676077759077095606415359288917196040861553303248625025683893055490625011528984130711354754578872568620367336893202776011169464820136364597419666657869080654867831879535030086972655212452953130993841841892554032975565224701596233370102717056934982354318395807985440247437556874590460181831241010130339721684335460530718558414515843646918356372349446508), (0,53873462579821951958853634502651384096466971348764902015429927133966052313198439301650798043344924748800529817507109114801222547582517425544847810774606901685874744077004401476681324113079500958165515489423530927211471140904661980298512269448312746210577937502861210298242634309390014393950758523255611800618246199712128858291030806782861173647621015235159634445078446731852911087316200687780642100235298282821033955715331684149894656836427034407618683817769121835669802994563952843644329167024460603648384496951730220996003955645252021271478566954569208429242002049109470514457792256325851287478439975885889598960600861671286862786419763633943933439702463437501855648699508502250294361929301375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow1, specialRow3, specialRow708, specialRow527, specialRow1147, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow1148, specialRow357, specialRow13, specialRow14, specialRow942, specialRow16, specialRow17, specialRow18, specialRow1459, specialRow19, specialRow20, specialRow637, specialRow2343, specialRow21, specialRow22, specialRow767, specialRow710, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow38, specialRow40, specialRow42, specialRow44, specialRow640, specialRow996, specialRow2225, specialRow46, specialRow945, specialRow49, specialRow370, specialRow51, specialRow371, specialRow998, specialRow52, specialRow535, specialRow53, specialRow54, specialRow770, specialRow771, specialRow56, specialRow373, specialRow59, specialRow60, specialRow1153, specialRow2093, specialRow376, specialRow61, specialRow642, specialRow948, specialRow63, specialRow67, specialRow1795, specialRow68, specialRow69, specialRow846, specialRow847, specialRow1718, specialRow72, specialRow384, specialRow950, specialRow1351, specialRow643, specialRow386, specialRow713, specialRow544, specialRow2028, specialRow545, specialRow387, specialRow644, specialRow78, specialRow2031, specialRow715, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow391, specialRow774, specialRow2344, specialRow89, specialRow95, specialRow646, specialRow552, specialRow776, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow399, specialRow401, specialRow2345, specialRow555, specialRow402, specialRow1044, specialRow1423, specialRow1081, specialRow130, specialRow650, specialRow406, specialRow2170, specialRow1720, specialRow723, specialRow410, specialRow2135, specialRow140, specialRow147, specialRow1201, specialRow417, specialRow418, specialRow568, specialRow570, specialRow2286, specialRow420, specialRow2287, specialRow154, specialRow423, specialRow156, specialRow658, specialRow2230, specialRow424, specialRow789, specialRow425, specialRow426, specialRow2346, specialRow2101, specialRow2102, specialRow1425, specialRow574, specialRow2347, specialRow163, specialRow165, specialRow437, specialRow438, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow445, specialRow665, specialRow172, specialRow173, specialRow666, specialRow579, specialRow1160, specialRow580, specialRow179, specialRow181, specialRow581, specialRow183, specialRow726, specialRow185, specialRow187, specialRow727, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow960, specialRow194, specialRow582, specialRow463, specialRow196, specialRow1161, specialRow730, specialRow588, specialRow1801, specialRow799, specialRow961, specialRow468, specialRow220, specialRow1760, specialRow1761, specialRow1762, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1802, specialRow2348, specialRow2349, specialRow2350, specialRow1805, specialRow2351, specialRow2352, specialRow2353, specialRow2354, specialRow2355, specialRow2356, specialRow1812, specialRow2357, specialRow2358, specialRow2359, specialRow2360, specialRow2361, specialRow2362, specialRow2363, specialRow2364, specialRow2365, specialRow2366, specialRow2367, specialRow2333, specialRow2075, specialRow2368, specialRow2335, specialRow2369, specialRow2370, specialRow2079, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow1110, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow332, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow1931, specialRow336, specialRow2341, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow2371, specialRow1932]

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

end MartonPFR.Certificate.Klbranch58.R5
