import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch26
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
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63

open Convexity

namespace MartonPFR.Certificate.Klbranch26.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,47,817,10,9,102,104,44,528,527,526,17,12,18,22,19,190,142,50,85,105,275,379,26,792,93,81,643,119,96,5,135,71,68,69,403,60,24,15,25,283,284,210,28,8,29,30,440,645,639,446,447,448,452,453,426,459,558,458,405,457,451,449,460,252,450,454,239,462,62,110,537,536,490,461,463,464,465,294,130,295,186,368,224,46,108,151,178,691,155,70,156,72,73,539,534,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,274,481,699,501,646,111,91,112,14,84,16,113,114,55,116,122,90,45,466,486,487,488,123,124,396,80,126,127,491,492,493,222,160,693,694,131,132,64,133,497,806,139,140,141,117,138,412,413,143,144,4,498,499,227,49,145,390,226,500,154,503,504,158,505,427,61,546,540,547,541,223,20,196,350,533,535,165,166,675,683,171,172,98,702,167,173,174,175,176,177,37,38,508,502,474,475,509,510,520,514,515,655,656,658,518,181,7,389,391,392,393,818,220,221,529,530,692,531,532,538,542,543,544,545,548,550,758,408,56,152,82,551,401,402,516,517,553,554,555,682,556,246,650,230,153,814,819,820,232,229,129,415,416,684,557,441,695,696,559,242,261,561,254,562,257,685,563,565,686,566,256,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,1,2,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,1,1,2,1], [(2,-3260876157337272001287637285702765528712544425945139049829327502550604748408636480256533414066736376207381540271683157325157617642112714675822535253464696091856114918244104154235695186705049891312236148442893185188962525600201937944038149088788465379575055133192087041364253103230467866891280636026021256310733421168158912259810048349803565562113374091283169039722334463142360148141494127801049182837059408367627523998316447088686349073961098697752343105109751797311602585881748101296484191543193885408958433167917962990142671099257980556579724041869623878221356383070648607497903096548982540638224012076390882299300375853567177247173721596973439879565208797362623094654286971518723895744), (1,-1145659448150803927984793732752500231047393350908680096444698881368959668499764809443470429289788505393811277748010591307971107279500600571176453418235936915866794649074413023521494279225748287071002468051912066923285148063062720978968465610278899733268037060544275582503392760506385322540959328040331851642894709349339704014159266444067409694478196894296921717482991506054412453290491072319039046064118133869554700128895364593464711290277268709132101436869258397639039251303841315250489283325536218079060005174968580793107291084930525475931231494447596176502076789385454476108686399219131411590538134838500007521906538171195292149764438085029135676962728954295614685964985615471807382131), (0,425775937815667685581979260995103053553329731418001434420871135230138159328305879119176483261185411859805468254065429486759765081425693300716409983435722859533347570671589027768388772130164208207801813297740148439580462126156665793368534737676834172377803670730884188314166076362483812292518299406379299855865108091849814725617218645394916442718247510326873521699879878305208290305264923005780933008072516566418128690480586802575710539084053964125868416261070903097386469017147798580383771567148824046272426546073093082494612824295918200322747979209792570753538569399130119658434538730324370247900580226238625907199148212979203910186593982556142256082320032259177659649386418896936580000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow1488, specialRow835, specialRow351, specialRow633, specialRow3, specialRow708, specialRow526, specialRow527, specialRow4, specialRow5, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow14, specialRow942, specialRow16, specialRow17, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow1489, specialRow944, specialRow23, specialRow24, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow44, specialRow533, specialRow46, specialRow47, specialRow48, specialRow49, specialRow370, specialRow371, specialRow52, specialRow372, specialRow535, specialRow53, specialRow54, specialRow771, specialRow894, specialRow56, specialRow373, specialRow59, specialRow60, specialRow61, specialRow538, specialRow642, specialRow63, specialRow67, specialRow68, specialRow540, specialRow69, specialRow846, specialRow897, specialRow541, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow384, specialRow543, specialRow898, specialRow74, specialRow712, specialRow1491, specialRow643, specialRow386, specialRow544, specialRow387, specialRow77, specialRow388, specialRow82, specialRow951, specialRow389, specialRow716, specialRow84, specialRow1492, specialRow392, specialRow89, specialRow91, specialRow1493, specialRow394, specialRow95, specialRow96, specialRow97, specialRow553, specialRow99, specialRow100, specialRow101, specialRow105, specialRow106, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow115, specialRow117, specialRow118, specialRow119, specialRow120, specialRow399, specialRow401, specialRow720, specialRow554, specialRow1494, specialRow1377, specialRow1243, specialRow722, specialRow1495, specialRow1496, specialRow649, specialRow723, specialRow1199, specialRow409, specialRow1200, specialRow410, specialRow1379, specialRow133, specialRow136, specialRow1424, specialRow414, specialRow140, specialRow142, specialRow654, specialRow565, specialRow1003, specialRow902, specialRow145, specialRow785, specialRow1201, specialRow419, specialRow788, specialRow1497, specialRow420, specialRow1498, specialRow1499, specialRow156, specialRow658, specialRow424, specialRow790, specialRow959, specialRow724, specialRow432, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow577, specialRow578, specialRow167, specialRow442, specialRow446, specialRow169, specialRow665, specialRow172, specialRow174, specialRow580, specialRow175, specialRow177, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow183, specialRow185, specialRow667, specialRow187, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow796, specialRow582, specialRow459, specialRow463, specialRow196, specialRow197, specialRow585, specialRow199, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1500, specialRow1501, specialRow1502, specialRow1503, specialRow1504, specialRow1505, specialRow1506, specialRow1507, specialRow1508, specialRow1509, specialRow1510, specialRow1511, specialRow1512, specialRow1513, specialRow1514, specialRow1515, specialRow1516, specialRow1517, specialRow1518, specialRow1519, specialRow1520, specialRow1521, specialRow1522, specialRow298, specialRow1523, specialRow1524, specialRow1525, specialRow1526, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1527, specialRow1528, specialRow1529, specialRow1530, specialRow1531, specialRow1532]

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

end MartonPFR.Certificate.Klbranch26.R5
