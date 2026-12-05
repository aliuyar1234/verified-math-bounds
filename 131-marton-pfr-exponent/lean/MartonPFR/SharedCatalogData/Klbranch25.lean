import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch25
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
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special61

open Convexity

namespace MartonPFR.Certificate.Klbranch25.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,105,275,379,3,26,792,93,81,643,119,96,19,5,135,71,68,69,9,283,284,210,27,28,8,29,30,22,44,440,645,639,446,447,448,449,450,451,405,457,458,459,453,239,98,454,460,252,452,558,561,557,529,538,461,463,464,465,294,130,295,186,368,224,108,101,808,809,46,151,178,691,155,70,156,72,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,62,4,535,462,102,66,103,100,47,699,501,646,14,15,84,16,113,114,55,116,537,545,122,466,486,488,139,171,182,786,61,427,60,274,540,481,490,396,80,126,127,539,532,45,491,492,493,693,694,131,132,406,64,133,546,110,498,140,141,25,117,138,412,403,413,111,143,144,787,129,544,531,90,487,499,227,49,145,390,226,500,154,38,502,503,504,158,655,656,657,658,659,505,533,426,547,534,541,223,20,196,350,165,166,675,683,172,246,225,222,167,173,174,175,176,177,474,475,509,510,408,682,514,515,213,181,518,520,778,779,389,391,208,455,521,392,393,91,82,401,402,220,221,526,527,530,692,536,542,543,548,550,728,681,7,551,230,516,517,553,554,555,24,556,650,104,528,153,232,229,415,416,684,441,695,696,559,685,240,697,698,37,242,261,11,245,562,257,565,686,566,248,251,160,571,570,578,579,445,593,594,757,758,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1], [(2,-297518398268081644404123087121425649397440467996151303907215014879110617599085918487095591314126049136019507035112105245504781244723987442845238359142320304240898470001483101461555568595516381746900069294436890335991205420356868217409129769714441662058003486871617874020842036773292644191445685840407568029873340486218121712590446917328866856620511378138664145904012074586407935318253023682648251038765883723395389527301896814408022947112598916736062543658184734077905271573239668431427376441859296950389241936179569528384176349293418071845279129872642233421661846962525056102686007022943763829526190930022917460020437261823034985646704412654776810188872413372774069540482), (1,-94784249048184346169840446681719758215177287592173665478050465824641761249284886621456956988742180149481729909970318946779288379674399228571885339671760453769801638797015502802582396213733444902341573453277057366414263247510596807289051393068535184601309693208717175687224982089214406716094517021121531786570033224834959611472164361623434971943058984503331371405982588238460945427321243916302612950683124209994777243248841848686824695399167062262803915053127871116837860957139439502451002492735424011157713431560126450697883063875826031413163547919798159955454175110707384273397864349460166061511115193253661695465637450979588768029679107320778288668390009386076042614690), (0,37341523229788108015808441716974726920209921745980429566581150785288188663838995767500956079367752160892581557920641832513531526682989584728107222477423767713579101834009153549799084594794016275534299251196211175151255079382038216277455873816639548814281593595595246658286892886756463289792784521508327234106400786316346071219243202621542662633705663058606030419672810492786552242011686582085820322112570184463433527929048521129684817165501473835317441103004626405586465525906484647645242438283251226339679661616264642397638205524165964375519117013584378222791864600729982866686822206685509552022510576056914484568692384422587613882003631986584348469331217187964906927500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow708, specialRow526, specialRow527, specialRow4, specialRow5, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow1459, specialRow19, specialRow359, specialRow1238, specialRow1460, specialRow23, specialRow24, specialRow768, specialRow27, specialRow1149, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow1239, specialRow35, specialRow531, specialRow890, specialRow367, specialRow891, specialRow42, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow946, specialRow369, specialRow841, specialRow370, specialRow51, specialRow371, specialRow998, specialRow52, specialRow535, specialRow536, specialRow53, specialRow54, specialRow842, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow375, specialRow896, specialRow1418, specialRow538, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow381, specialRow69, specialRow383, specialRow846, specialRow847, specialRow897, specialRow541, specialRow72, specialRow73, specialRow542, specialRow384, specialRow711, specialRow1154, specialRow74, specialRow712, specialRow386, specialRow714, specialRow544, specialRow75, specialRow387, specialRow77, specialRow79, specialRow82, specialRow951, specialRow389, specialRow716, specialRow773, specialRow391, specialRow774, specialRow86, specialRow392, specialRow1461, specialRow89, specialRow90, specialRow91, specialRow394, specialRow549, specialRow94, specialRow95, specialRow775, specialRow96, specialRow97, specialRow553, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow112, specialRow114, specialRow117, specialRow118, specialRow119, specialRow120, specialRow401, specialRow720, specialRow122, specialRow405, specialRow649, specialRow650, specialRow408, specialRow1199, specialRow409, specialRow1200, specialRow1155, specialRow132, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow412, specialRow414, specialRow562, specialRow140, specialRow142, specialRow565, specialRow1003, specialRow147, specialRow1201, specialRow1156, specialRow655, specialRow152, specialRow420, specialRow423, specialRow156, specialRow658, specialRow424, specialRow790, specialRow429, specialRow430, specialRow959, specialRow724, specialRow432, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow440, specialRow577, specialRow578, specialRow442, specialRow446, specialRow794, specialRow170, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow194, specialRow582, specialRow583, specialRow195, specialRow797, specialRow463, specialRow196, specialRow197, specialRow465, specialRow585, specialRow1005, specialRow855, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1462, specialRow1463, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow242, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow800, specialRow801, specialRow593, specialRow1464, specialRow1465, specialRow1466, specialRow1431, specialRow1432, specialRow1467, specialRow1468, specialRow1469, specialRow1436, specialRow1470, specialRow1471, specialRow1472, specialRow1473, specialRow1474, specialRow1475, specialRow1476, specialRow1444, specialRow1477, specialRow1478, specialRow1447, specialRow1479, specialRow1480, specialRow1450, specialRow298, specialRow1481, specialRow1452, specialRow1482, specialRow1483, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow1455, specialRow1456, specialRow1484, specialRow1485, specialRow1486, specialRow1487]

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

end MartonPFR.Certificate.Klbranch25.R5
