import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch37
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
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76

open Convexity

namespace MartonPFR.Certificate.Klbranch37.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,427,7,8,17,12,18,142,50,85,3,792,93,81,643,119,96,71,68,69,229,30,111,24,15,25,19,9,283,284,210,26,275,27,28,29,645,22,105,639,446,447,448,452,453,426,405,457,458,459,460,252,450,449,462,799,97,800,61,537,540,294,130,295,186,368,5,224,46,108,151,178,691,155,70,156,72,73,451,539,534,35,471,120,86,473,88,39,380,381,382,44,476,477,478,479,480,101,102,66,103,60,274,481,542,47,699,501,646,14,84,16,113,114,55,116,122,90,45,466,486,487,488,123,124,77,761,762,490,80,126,127,491,492,493,222,160,129,693,694,62,64,133,139,140,141,117,138,547,548,412,403,413,143,144,246,247,650,651,4,498,110,227,49,145,390,226,500,154,557,558,561,544,538,91,157,38,502,503,504,158,135,505,541,20,196,350,533,535,165,166,675,683,171,172,454,98,702,173,37,508,474,475,241,713,509,510,408,682,703,704,526,527,190,514,515,518,520,553,554,407,455,521,392,393,82,175,770,401,402,220,221,529,530,499,692,396,531,532,536,128,543,545,546,167,550,655,131,132,780,781,551,552,230,100,516,517,826,827,10,208,239,720,242,495,461,464,415,416,153,232,555,684,441,695,696,559,261,254,257,685,565,686,104,566,256,248,251,570,578,571,579,445,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1], [(2,-1179925210574477179263890042575732187029314626544199962591994530311045932004867426374416079311410880422345210390384121115881165930519234678510791238290293261507179254797531033425314815064064669902210544531076779666336219623260065420788438045175420593644708307134747551717473186348995412490740877638937476708329295934205011533364572948153605144592974345364699396300903136839113360205303997087836895958433271510273494545356257473050832214612238074949188487132286322255076742200869933804407562599667691701606941282554028383531042322633399092759514115930465834968475123243756338854140524957272556946360903531217263383771270643252527176381548787653341558325880317896412804113920687560702600834922), (1,-860562073889620833895283373336712256754837338347355286854078404993649773660570846231763800987348964007158635558979573502846836619224656720603596836232083965321261805369459368747327815625776310470697850072064802506751021590073369025828481027882252080304814554040399407661927821564338437143500675720386693546833148797669445300639908067510573917384938039476450704053784860774574626932720287912028595709138714959791323216279814533561874798592270577599394920915712409183402934897535674382012290892654667101650565239814840969555946597477619257824052577268492104197449653941992945157839510703862184698163121724498838202648313475423188428169227696062440139395664306818240893188012104332455711741708), (0,195377621516345253480056605291521473463609164596856982202866301443147794625037689865862186851475467995963238860603395270960534342216165695668008082563524403462127885818967419879370397217562062716046681715678452309929639378515943821074226765920294627961714556646413766113917670702469500638882148880697466181714030065458252674696781515057291542935255161500205466378373153489543015799436164228502725709086787228526671341747150013735457031763782692499747264005115801365310267291912479323291353140416001256516129110422719618432513065231498512834055900882229143789022354186327692375071001260950212053746285950515217490010750214783190837131947105945295791378302389409670584898352940598234876461000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow632, specialRow351, specialRow3, specialRow526, specialRow527, specialRow5, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow13, specialRow14, specialRow16, specialRow18, specialRow19, specialRow20, specialRow21, specialRow709, specialRow1756, specialRow24, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow892, specialRow42, specialRow44, specialRow533, specialRow46, specialRow47, specialRow48, specialRow49, specialRow1602, specialRow51, specialRow371, specialRow52, specialRow372, specialRow641, specialRow535, specialRow54, specialRow771, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow376, specialRow1794, specialRow61, specialRow642, specialRow63, specialRow67, specialRow379, specialRow1795, specialRow380, specialRow68, specialRow540, specialRow999, specialRow69, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow384, specialRow543, specialRow74, specialRow643, specialRow386, specialRow713, specialRow544, specialRow1603, specialRow75, specialRow77, specialRow79, specialRow848, specialRow715, specialRow82, specialRow951, specialRow717, specialRow774, specialRow87, specialRow90, specialRow91, specialRow395, specialRow549, specialRow1604, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow553, specialRow98, specialRow99, specialRow100, specialRow101, specialRow104, specialRow105, specialRow107, specialRow647, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow648, specialRow120, specialRow399, specialRow401, specialRow554, specialRow1605, specialRow127, specialRow850, specialRow405, specialRow649, specialRow131, specialRow650, specialRow406, specialRow1199, specialRow1200, specialRow1379, specialRow133, specialRow852, specialRow1796, specialRow1797, specialRow1798, specialRow1046, specialRow140, specialRow653, specialRow141, specialRow142, specialRow1002, specialRow902, specialRow145, specialRow1201, specialRow417, specialRow418, specialRow1698, specialRow152, specialRow420, specialRow657, specialRow423, specialRow156, specialRow157, specialRow1799, specialRow158, specialRow571, specialRow959, specialRow431, specialRow574, specialRow162, specialRow163, specialRow164, specialRow1758, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow167, specialRow442, specialRow446, specialRow665, specialRow447, specialRow172, specialRow173, specialRow725, specialRow580, specialRow175, specialRow177, specialRow179, specialRow452, specialRow181, specialRow581, specialRow453, specialRow1800, specialRow726, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow583, specialRow463, specialRow196, specialRow197, specialRow199, specialRow467, specialRow218, specialRow1801, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1569, specialRow1760, specialRow1761, specialRow1762, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1802, specialRow1803, specialRow1804, specialRow1767, specialRow1805, specialRow1806, specialRow1807, specialRow1808, specialRow1809, specialRow1810, specialRow1811, specialRow1812, specialRow1813, specialRow1814, specialRow1815, specialRow1816, specialRow1817, specialRow1818, specialRow1819, specialRow1820, specialRow1821, specialRow1822, specialRow1823, specialRow1824, specialRow1825, specialRow1826, specialRow1827, specialRow1828, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow1829, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow515, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow1830, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1792, specialRow1831, specialRow1753]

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

end MartonPFR.Certificate.Klbranch37.R5
