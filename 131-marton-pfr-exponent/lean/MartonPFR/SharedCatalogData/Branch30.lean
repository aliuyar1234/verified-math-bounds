import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch30
import MartonPFR.CommonCatalogData.Library
import MartonPFR.SharedCatalogData.Library
import MartonPFR.ResolvedData.Common0
import MartonPFR.ResolvedData.Common1
import MartonPFR.ResolvedData.Common2
import MartonPFR.ResolvedData.Common3
import MartonPFR.ResolvedData.Common4
import MartonPFR.ResolvedData.Common5
import MartonPFR.ResolvedData.Common6
import MartonPFR.ResolvedData.Common7
import MartonPFR.ResolvedData.Common8
import MartonPFR.ResolvedData.Common9
import MartonPFR.ResolvedData.Common10
import MartonPFR.ResolvedData.Common11
import MartonPFR.ResolvedData.Common13
import MartonPFR.ResolvedData.Common14
import MartonPFR.ResolvedData.Common15
import MartonPFR.ResolvedData.Common16
import MartonPFR.ResolvedData.Common17
import MartonPFR.ResolvedData.Common18
import MartonPFR.ResolvedData.Common19
import MartonPFR.ResolvedData.Common20
import MartonPFR.ResolvedData.Common21
import MartonPFR.ResolvedData.Common22
import MartonPFR.ResolvedData.Common23
import MartonPFR.ResolvedData.Common24
import MartonPFR.ResolvedData.Common25
import MartonPFR.ResolvedData.Common26
import MartonPFR.ResolvedData.Common27
import MartonPFR.ResolvedData.Common28
import MartonPFR.ResolvedData.Common29
import MartonPFR.ResolvedData.Common30
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65

open Convexity

namespace MartonPFR.Certificate.Branch30.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,17,12,18,9,19,130,142,50,85,5,6,726,727,643,119,96,171,84,172,229,30,111,105,275,403,60,283,284,210,27,28,29,182,139,645,22,639,98,446,447,448,452,453,426,454,405,457,458,459,460,252,451,462,477,135,499,20,186,128,368,3,73,450,539,541,35,471,68,120,86,473,88,478,39,480,124,294,380,381,382,476,479,101,66,103,100,274,481,47,90,222,223,699,37,646,508,501,91,112,62,4,535,110,498,490,537,545,155,69,156,122,45,466,486,487,488,449,547,491,492,493,455,692,108,129,693,694,497,160,140,141,25,117,138,412,413,143,144,427,546,224,406,158,14,165,752,46,227,49,145,390,226,500,15,154,157,38,502,503,504,80,505,61,540,196,350,533,166,173,474,475,509,510,408,386,387,514,515,729,730,705,706,707,516,517,181,178,518,553,554,521,392,393,401,402,220,221,529,530,295,396,531,532,534,536,538,542,543,544,548,550,571,758,681,551,56,151,152,70,230,71,113,24,232,555,415,416,239,684,558,557,695,696,242,261,559,254,257,563,565,566,256,248,561,461,251,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,2,1,2,1,2,1,1,2,2,1,2,1,2,1,1,2,1,1,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-72262049825310265026761466674394424536404895850763061973140346104766991306963807218503830239867925416168997501571940947842004753956248114865335222775317665624372890883756338007506996254694073823787453983823233275037980050899618345289803770447192128059625753805672143996585680181058190565117523192336701114624175942360458306265129538632206881260475563075979999692776161373423247311582081590909181273630997991820964402026326776106696549099180647717251441468396104287135524407535801998850022359139202757595028503873288082354608562271219403498573625054104803607509287202508453153575555673034403081098607736959148935005074052853241573707510371070929614454363512073945548724055181874556786), (1,-35452550681073684786365359104349752338742942628936470783431841080973505478809687806570695403436587403899950269245259687304011140294506564424314345224458185874525991435708861938757948487596830294006706800353296885337359102281241892137442319862743632133223634198743245974136018927195082951707941480318892476837949295272844502888474722765979097602598597839247331868168019240733487765640871459499034513675146323515600355442324465224261190612015744181100069401227182058981200718192153392623783838531191367733421345595953035160652746860318898281325491803845552541963559841429265776892243257062927643703371649758480922307543059925701294416955034465831203371770201174785182941923079856762320), (0,10642334152861651578301305221077181983721238011316794913166074688345096383835907489302899370240588500412838202705041274612992183484804548969995072125650312631133884953415499376161719223277527572929171140967205441652201919566721173199828201910932088936190121172326039353407449721787030593357353517182797780795492164116743259932589114696237997790560162764396207518251622867464381045504993397071916835519774724959945048992233270810380171654074789946196271179404151643302340181280785739594586826008880751418682818776642862595139379171439592970886242502620180118366456065141810016379133818567103820362901903794609049427316443133958920471020856291966206013612689876847535362768363800321875)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow761, commonRow365, commonRow366, commonRow3, commonRow826, commonRow4, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow9, commonRow376, commonRow10, commonRow377, commonRow12, commonRow378, commonRow379, commonRow15, commonRow17, commonRow381, commonRow632, commonRow21, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow1293, commonRow1181, commonRow35, commonRow1526, commonRow830, commonRow36, commonRow765, commonRow38, commonRow39, commonRow395, commonRow634, commonRow45, commonRow544, commonRow635, commonRow545, commonRow637, commonRow47, commonRow49, commonRow53, commonRow54, commonRow768, commonRow547, commonRow548, commonRow1182, commonRow769, commonRow1358, commonRow921, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow67, commonRow70, commonRow1011, commonRow771, commonRow71, commonRow73, commonRow74, commonRow409, commonRow702, commonRow413, commonRow77, commonRow414, commonRow80, commonRow834, commonRow640, commonRow418, commonRow554, commonRow555, commonRow83, commonRow422, commonRow86, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow96, commonRow97, commonRow926, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow110, commonRow111, commonRow113, commonRow434, commonRow117, commonRow560, commonRow1527, commonRow1492, commonRow778, commonRow643, commonRow1566, commonRow835, commonRow439, commonRow128, commonRow129, commonRow1296, commonRow443, commonRow563, commonRow708, commonRow929, commonRow1184, commonRow1567, commonRow838, commonRow451, commonRow150, commonRow712, commonRow155, commonRow158, commonRow784, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow175, commonRow573, commonRow183, commonRow575, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow191, commonRow192, commonRow195, commonRow197, commonRow577, commonRow199, commonRow200, commonRow840, commonRow787, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow790, commonRow660, commonRow580, commonRow468, commonRow207, commonRow209, commonRow791, commonRow211, commonRow584, commonRow215, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow271, commonRow662, commonRow272, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow285, commonRow287, commonRow587, commonRow1532, commonRow1533, commonRow1534, commonRow1535, commonRow1536, commonRow1537, commonRow1538, commonRow1539, commonRow1540, commonRow1541, commonRow1542, commonRow1543, commonRow1544, commonRow1545, commonRow1546, commonRow1547, commonRow1548, commonRow1549, commonRow1550, commonRow1551, commonRow1552, commonRow1553, commonRow1554, commonRow510, commonRow1555, commonRow1556, commonRow1557, commonRow1558, commonRow317, commonRow320, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1561, commonRow1562, commonRow1563, commonRow1564, commonRow1565]

theorem innerChecked : inner.sharedCheck rows columns.size (resolvedTerms signedData) := by
  apply inner.checkedResolved
  decide +kernel

theorem innerAssembled {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (val : OrdinaryValues (homogeneous w F) τ meanings x) (shared : SharedValues w F τ sharedMeanings x)
    (cl : ClusterValues w F τ sharedMeanings x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ commonContext.diagonal.value commonContext.general.value commonContext.points) : sparseValue inner.target x≤0 :=
  inner.withResolved rowsChecked rowsSize nonpositive signedData innerChecked w F sym τ ha val shared cl obj h

end MartonPFR.Certificate.Branch30.R5
