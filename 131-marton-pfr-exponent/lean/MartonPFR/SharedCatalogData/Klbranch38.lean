import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch38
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
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76

open Convexity

namespace MartonPFR.Certificate.Klbranch38.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,784,239,98,643,119,96,71,68,69,229,30,111,24,15,25,19,9,283,284,210,26,275,27,28,8,22,44,440,526,700,60,645,105,639,446,447,448,452,453,426,405,457,458,459,460,252,454,462,62,110,701,518,61,427,537,540,186,368,5,224,46,108,151,178,691,155,70,3,156,72,29,73,451,539,534,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,274,481,542,47,699,501,646,14,84,16,113,57,55,114,59,116,122,90,123,124,77,761,762,490,81,80,93,126,127,45,491,492,493,222,160,129,693,466,694,131,132,64,133,487,130,139,140,141,117,138,450,449,547,548,412,403,413,143,144,246,247,650,651,4,498,499,702,227,49,145,390,226,500,223,154,557,558,561,544,538,91,157,38,502,503,486,504,158,135,505,541,20,196,350,533,535,166,165,675,683,167,171,172,173,174,175,176,177,37,508,474,475,241,713,509,510,408,461,464,514,515,181,389,391,455,521,392,393,740,741,82,522,523,524,525,527,401,402,220,221,529,530,295,692,396,531,532,488,128,543,545,546,550,655,536,7,551,553,554,555,242,495,415,416,230,208,153,232,708,104,709,520,684,441,695,696,559,685,240,697,698,261,254,257,565,686,566,256,248,251,570,578,571,579,445,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1], [(2,-13856717317648880557505692134089060726907586428981902122732533707683910462060738996162020824100029020432447888125325893425813018984486712289377396116192787589081339536015465007230123479351861035027242765588899769446019986273266282653283499849085244830582823572165085004334413676275085911711234825218858526593453450730292140482575876372593586831320840671204356484830440894961502234506383628651561960838079434060043313157071587707359440849044091918011010982111917440419499125198802497925047711327783899066599243798574074656677360035512098172907471551580617387063290687693994982702448527303156313654571265096062876065579734669945852053512607352483044699709812960242351452838274369375374), (1,-10324439535312549445882122616498206639775673367706515121038694993049493214544811449241218714679491738980161929581830260634108814555729846487297581333078483007584521305289703058456274674765666553495545099171166393205305108249041896426624337736835025870881362346132062728686090979064814946993333181120542487141794019812647308082729689919280869608621217023497071063160090143942110321735147614139161982625267906645579024407715286748834199846454590803302729130678552788014852948174601085418243307380407050045371112956798440408436235702249597007050682780084213625337975231871112925195931619831121393074796766891071729719579146382518417728696690099604172917405091103672137556191700680481016), (0,2304984592672733427588825281138957117744727474946600987099461247369596421500623004957084787495715221042964922510965782871690114643829033754704316252539851562217435384459883704659064042507301820407310358750401749676320622857456586969241461882893917788716756241710700484491945496203255685154347509628362302012452205585566753336709548308373319668124862465487548730406187009809218933277652046978488849354609369938450818741690293038397454957834342269530187113879220808051722123302486659806943814344836459591576788468910086501898137682229343136724983422971916494495749584868417708710949709008874819913948778408679559742183652759325679145164349662071470560362045114171705283266303208279000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow352, specialRow527, specialRow5, specialRow528, specialRow766, specialRow7, specialRow8, specialRow356, specialRow529, specialRow357, specialRow13, specialRow14, specialRow16, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow530, specialRow1756, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow892, specialRow42, specialRow44, specialRow640, specialRow46, specialRow47, specialRow49, specialRow1602, specialRow51, specialRow371, specialRow52, specialRow372, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow376, specialRow61, specialRow538, specialRow377, specialRow642, specialRow63, specialRow1832, specialRow67, specialRow379, specialRow1795, specialRow380, specialRow68, specialRow540, specialRow999, specialRow69, specialRow897, specialRow72, specialRow1490, specialRow1664, specialRow73, specialRow542, specialRow543, specialRow385, specialRow74, specialRow712, specialRow643, specialRow386, specialRow713, specialRow544, specialRow1603, specialRow75, specialRow387, specialRow644, specialRow76, specialRow77, specialRow82, specialRow951, specialRow716, specialRow84, specialRow548, specialRow392, specialRow89, specialRow90, specialRow91, specialRow92, specialRow395, specialRow549, specialRow550, specialRow551, specialRow94, specialRow95, specialRow96, specialRow97, specialRow552, specialRow553, specialRow98, specialRow99, specialRow100, specialRow101, specialRow105, specialRow397, specialRow107, specialRow647, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow120, specialRow401, specialRow720, specialRow402, specialRow900, specialRow405, specialRow649, specialRow406, specialRow410, specialRow852, specialRow414, specialRow1798, specialRow140, specialRow1697, specialRow142, specialRow902, specialRow145, specialRow417, specialRow418, specialRow419, specialRow1698, specialRow150, specialRow152, specialRow1833, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow158, specialRow572, specialRow427, specialRow573, specialRow959, specialRow724, specialRow431, specialRow432, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow438, specialRow576, specialRow577, specialRow578, specialRow442, specialRow446, specialRow794, specialRow170, specialRow665, specialRow447, specialRow172, specialRow173, specialRow666, specialRow580, specialRow175, specialRow177, specialRow179, specialRow181, specialRow581, specialRow453, specialRow1800, specialRow726, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow960, specialRow796, specialRow582, specialRow728, specialRow583, specialRow459, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow467, specialRow1801, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1569, specialRow1760, specialRow1761, specialRow1762, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow800, specialRow801, specialRow593, specialRow1802, specialRow1803, specialRow1804, specialRow1767, specialRow1805, specialRow1806, specialRow1807, specialRow1808, specialRow1809, specialRow1810, specialRow1811, specialRow1812, specialRow1813, specialRow1814, specialRow1815, specialRow1816, specialRow1817, specialRow1818, specialRow1819, specialRow1820, specialRow1821, specialRow1822, specialRow1823, specialRow1824, specialRow1825, specialRow1826, specialRow1827, specialRow1828, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow1829, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow515, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow1830, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1792, specialRow1831, specialRow1753]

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

end MartonPFR.Certificate.Klbranch38.R5
