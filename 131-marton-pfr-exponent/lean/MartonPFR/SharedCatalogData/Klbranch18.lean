import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch18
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
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51

open Convexity

namespace MartonPFR.Certificate.Klbranch18.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,427,7,8,102,104,44,528,527,526,17,12,18,22,19,190,142,50,85,105,275,379,3,26,792,93,81,436,96,70,24,15,25,9,283,284,210,27,28,29,30,440,700,60,645,639,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,454,239,462,62,110,701,518,461,463,464,465,130,223,186,368,5,224,46,108,151,178,691,155,68,156,72,73,539,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,66,103,98,99,100,534,548,47,699,501,646,111,91,112,14,84,16,113,114,55,116,537,545,69,122,466,486,488,90,123,124,61,274,540,481,490,80,126,127,547,532,45,491,492,493,20,455,128,692,129,693,694,4,546,498,139,140,141,117,138,412,403,413,143,144,227,49,145,390,226,500,154,557,558,561,544,538,38,502,503,504,158,135,505,533,196,350,165,166,675,683,171,172,173,37,508,474,475,509,510,795,796,797,386,387,514,515,521,392,393,82,401,402,220,221,529,530,295,499,396,531,535,536,542,543,222,487,167,550,655,408,119,230,516,517,553,554,555,229,682,556,551,153,232,708,709,520,415,416,684,57,441,11,695,696,559,242,261,562,257,685,565,686,566,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1,2], [(2,-488338713815943535559631107239852885429001250209560880849193873609678305302302305424868750420424372209024617357534342789933964614858320943400699536875074209707158170762736727351191472815539961626175532336738395523365278379304862300750382368758314844419107790875715059522888623478787741354982221147695760808081438312161474152364243577278527026033523066084455758326885873161472490813720283000829642705264307940621930549212486681626764769574540640766912021359139238147237357374805726233097478254033992310315949938293075915485435323181944777891609473453769584247033293615147275205947773390555775261756370880859464705403693594095032963271576457746543184427977461306989842732460012014431881744468428436), (1,-104884424562997472681346963430284397264430347890798857068358550553116605897983903706242835629323676590460407543915973132153869664045347341482402333580202701773670685671150730524742916097887621125101645597317773072042094687673312558127087673072273562564181051343718731993912447530383534956636175970467517798376456621380811091429890524122260380616643702759901790964933764477433164226128045981737300474456144462355557916316080666999522415115610734961240742638580248187352005224897342730363757026083037451215002421118124383236298446563078268528228054887219056800607049082450426014426433652620069108098305328708593510865543766540745333553785037400446588305089747583794543696863412177260939043152636698), (0,51041184815955554222617496591500046600314897149589179434869774179701174914674304042655789457146209654431070544098984751103730500854577059360226336840001418704903258806928082409481951560750579557517419658910355038965048509599240912452593158547489780137238982558614274918112582961863332207957295584101837661320030804035753199162400490123485606213745135945873176316275898035291683788173480807801230835091094309119190011338480888011377250427039749011168858641234141711071453824396011875122272514068962209549635011782275745708279303750445349656883159518192916617417014410863613982874680186418702303465215197215119247446399891664125471015597282513033799247594146891652175383149549253118591749755264375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow632, specialRow835, specialRow351, specialRow633, specialRow3, specialRow708, specialRow526, specialRow1147, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow529, specialRow357, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow530, specialRow23, specialRow362, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow368, specialRow42, specialRow1151, specialRow1152, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow946, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow999, specialRow69, specialRow383, specialRow846, specialRow847, specialRow72, specialRow73, specialRow542, specialRow384, specialRow74, specialRow643, specialRow386, specialRow544, specialRow545, specialRow387, specialRow76, specialRow77, specialRow78, specialRow547, specialRow81, specialRow82, specialRow951, specialRow90, specialRow91, specialRow394, specialRow395, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow98, specialRow99, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow648, specialRow120, specialRow399, specialRow401, specialRow554, specialRow402, specialRow557, specialRow558, specialRow130, specialRow650, specialRow406, specialRow1199, specialRow1200, specialRow410, specialRow1001, specialRow564, specialRow654, specialRow565, specialRow145, specialRow147, specialRow1201, specialRow568, specialRow152, specialRow420, specialRow423, specialRow156, specialRow571, specialRow572, specialRow573, specialRow959, specialRow574, specialRow163, specialRow164, specialRow165, specialRow166, specialRow437, specialRow438, specialRow575, specialRow440, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow445, specialRow446, specialRow169, specialRow170, specialRow665, specialRow172, specialRow173, specialRow906, specialRow1160, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow183, specialRow1202, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow195, specialRow463, specialRow196, specialRow197, specialRow199, specialRow1005, specialRow1203, specialRow730, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1204, specialRow1205, specialRow1206, specialRow1207, specialRow1208, specialRow1209, specialRow1210, specialRow1211, specialRow1212, specialRow1213, specialRow1214, specialRow1215, specialRow1216, specialRow1217, specialRow1218, specialRow1219, specialRow1220, specialRow1221, specialRow1222, specialRow1223, specialRow1224, specialRow1225, specialRow1226, specialRow298, specialRow1227, specialRow1228, specialRow1229, specialRow1230, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1231, specialRow1232, specialRow1233, specialRow1196, specialRow1197, specialRow1234]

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

end MartonPFR.Certificate.Klbranch18.R5
