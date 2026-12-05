import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch29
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
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66

open Convexity

namespace MartonPFR.Certificate.Klbranch29.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,19,190,6,5,84,14,165,66,44,142,50,85,643,119,96,71,68,69,9,26,785,60,105,275,403,283,284,210,29,18,30,526,773,174,645,22,639,446,447,448,449,450,451,452,453,426,459,558,458,405,457,460,252,454,239,462,294,130,295,186,368,8,561,531,135,427,546,155,70,156,72,12,73,539,534,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,103,274,481,47,699,501,646,111,91,112,62,4,535,110,498,490,15,16,113,537,545,122,90,45,466,486,487,488,123,124,489,406,547,491,492,493,108,129,693,694,139,140,141,497,223,25,117,138,412,413,143,144,158,557,544,145,390,226,500,776,777,224,154,538,38,502,503,504,80,505,61,533,540,20,196,350,166,225,222,98,702,171,172,173,37,508,474,46,475,49,227,509,510,408,520,514,515,721,722,178,519,681,553,554,407,389,391,518,208,455,521,7,392,393,401,402,220,221,28,529,530,499,692,396,532,542,543,548,167,550,780,781,551,536,552,516,517,24,17,415,416,230,104,528,232,229,555,684,695,696,559,242,261,254,257,563,565,566,248,461,251,160,571,570,578,579,445,593,594,757,758,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-24483142922470753526732848745452595647483684629399832510234980274787928687565767662947244680147404657703703316891072821163419297835080702719058371367895709532567268062803819428493024920435446026865463789103753973057158046052429867139957732290390335225957955603426076166164574444753545304866746442067642183165607077730570930751709420993461613150729305977944511819884248084439014708659744248761062124329496187580761580262294261003642797643228027930109586338883242313844520947300158491870163596839062097510945887829202782048679026100369055385376390511688415054142183423180037215161955820564459362644850802976283433052661507922691094765888), (1,-11872350484588047831798173782782626952787787111123771694695746053640908622246400387417225627281402643565167466082373262154920474909982330859559976653896181989931212624425133429703640797850880398176381221612455873042836548604527846386012918126739791795950228302742353724681565499460053060430412060139149512361095950793174317538733003848479399134198208211061917363923416521400283048887037039957139629905605507541803746131831761196064731527727973285659800120586236300636511560826254401403625253612886389505499054184078819517267265449762252237212181278755480456930402806404540936232977397045673941115596234269367014971519839604387191296775), (0,3606157705209244318626559724230417477933597757509304337959984256979859708765546652976536975365492396007484864504250141896209441834085420125101254472065927947824572876239348296298398180710792876618287824142777763523115144388909005743166696002692955200922453340984898447995164732820034920932060420923016230993766919913516060399817758157993032648193958672547313470024373127164715470215566511987142349841896310108563190068899371388345975443436729448541086722932059071606184861613461769875259516582459370113738339835926608662301939401406203834742180843641965416849773121258362367890988124597187723681728787964870421792810595732296680160000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow631, specialRow765, specialRow3, specialRow527, specialRow5, specialRow354, specialRow6, specialRow7, specialRow355, specialRow10, specialRow357, specialRow13, specialRow358, specialRow14, specialRow942, specialRow16, specialRow17, specialRow19, specialRow20, specialRow637, specialRow21, specialRow24, specialRow26, specialRow1375, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow893, specialRow840, specialRow44, specialRow996, specialRow46, specialRow47, specialRow48, specialRow49, specialRow50, specialRow997, specialRow52, specialRow641, specialRow535, specialRow771, specialRow843, specialRow844, specialRow56, specialRow57, specialRow373, specialRow59, specialRow60, specialRow1153, specialRow1418, specialRow63, specialRow64, specialRow65, specialRow845, specialRow67, specialRow379, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow711, specialRow543, specialRow74, specialRow1351, specialRow643, specialRow899, specialRow386, specialRow714, specialRow544, specialRow75, specialRow77, specialRow388, specialRow82, specialRow951, specialRow1376, specialRow548, specialRow391, specialRow85, specialRow87, specialRow392, specialRow1461, specialRow90, specialRow849, specialRow91, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow553, specialRow98, specialRow100, specialRow105, specialRow107, specialRow110, specialRow111, specialRow112, specialRow113, specialRow114, specialRow119, specialRow648, specialRow120, specialRow554, specialRow127, specialRow559, specialRow405, specialRow649, specialRow1568, specialRow407, specialRow1199, specialRow1200, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow783, specialRow1000, specialRow414, specialRow142, specialRow954, specialRow417, specialRow419, specialRow151, specialRow655, specialRow152, specialRow1535, specialRow156, specialRow157, specialRow1384, specialRow424, specialRow571, specialRow1318, specialRow959, specialRow431, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow578, specialRow167, specialRow442, specialRow446, specialRow665, specialRow172, specialRow173, specialRow906, specialRow580, specialRow179, specialRow181, specialRow453, specialRow182, specialRow185, specialRow1202, specialRow667, specialRow727, specialRow188, specialRow907, specialRow1279, specialRow189, specialRow456, specialRow192, specialRow668, specialRow960, specialRow194, specialRow796, specialRow582, specialRow459, specialRow460, specialRow463, specialRow584, specialRow196, specialRow585, specialRow199, specialRow1005, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1462, specialRow1463, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow593, specialRow1570, specialRow1571, specialRow1572, specialRow1573, specialRow1574, specialRow1575, specialRow1576, specialRow1577, specialRow1578, specialRow1579, specialRow1580, specialRow1581, specialRow1582, specialRow1583, specialRow1584, specialRow1585, specialRow1586, specialRow1587, specialRow1588, specialRow1589, specialRow1590, specialRow1591, specialRow1592, specialRow298, specialRow1593, specialRow1594, specialRow1595, specialRow1596, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow345, specialRow625, specialRow1597, specialRow1598, specialRow1599, specialRow1600, specialRow1601]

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

end MartonPFR.Certificate.Klbranch29.R5
