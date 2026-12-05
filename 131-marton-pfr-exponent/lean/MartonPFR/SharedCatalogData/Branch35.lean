import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch35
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common68
import MartonPFR.ResolvedData.Common70
import MartonPFR.ResolvedData.Common71

open Convexity

namespace MartonPFR.Certificate.Branch35.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,119,96,643,7,8,98,142,50,85,436,70,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,28,29,18,182,139,171,22,44,440,526,700,639,645,744,745,405,446,447,448,452,453,426,457,239,454,460,252,450,449,462,701,518,459,458,274,61,536,533,20,186,128,368,477,66,759,224,155,68,156,72,12,73,451,539,541,35,471,120,86,473,88,39,294,380,381,382,476,478,479,480,101,102,103,4,498,481,699,38,646,502,37,508,91,112,69,122,490,557,62,110,532,45,491,492,493,455,692,108,129,693,466,694,131,132,64,133,90,487,130,140,141,25,117,138,412,413,143,144,406,158,84,14,165,752,47,46,227,49,145,390,226,500,747,748,15,154,230,157,503,486,504,124,80,505,427,546,540,547,534,196,350,750,172,166,173,174,175,176,177,501,474,475,509,510,408,386,387,520,514,515,705,706,707,516,517,6,181,721,722,178,521,392,393,522,523,524,525,527,401,402,220,221,529,530,295,499,396,531,535,537,488,538,542,543,222,544,545,548,167,550,571,551,553,554,555,558,17,71,113,24,232,104,528,708,709,246,650,415,416,684,695,696,242,261,559,561,254,257,565,566,256,248,461,251,160,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-482271692739748678633066914403763858719225601746135516031443636877458457229420688629217876693196699803002167037665383088650024746105934659835098849460263584998941780336636139985023415824598085981225581664182666041886965977489210579532071588660002758313831273115787134643319933273184369076355725926626990573825188760215225509759598697652671170906929818677789125299051971818201091503847623963124746889528662247429522142292592236433665587402222250555273809251295035393748333199514274592191061111498048150739559998473601312362686319426141773684534296998772545637478602628024942192684341026754128538072982820364341088558952753212553332694571733424826141528948848), (1,-292839642847099429983092489648932450728219497417637725604756879796633660216645553896406195872246068161947680320811334866144727435877341983780783173410228816915603574905890374456061208238851382302026212541655392077123962203094460509063216822976721707567422424047571624055560794978106770892031807175586567315541441822887359069836523801406160588290576410475971940798924153433979117939785225663312136413561573095175474348901766377616998423638054654698107506425954717598224260212878950007136874726050446896320900068371995110819750137719709829084806643167677508365555590964607525801903152985833815300246970493423725893755656081579942051272348920723193278392942260), (0,76514907358950887415927465085499666045776411073779415146428360323455986850666341616629290425964477553892661299571934215124215890516970998057683089007967495932381106366629011635247794954069256812139741205462961285825516058089300060713639769047797840941039586700600550085910730115031159959404300249218085804584585662874689653840645652070804151690819780337129469048107756452668443811482114659529516137330046415485637455018221262635991796306737618214331260943906418708773345480802359162820028999009321439693839629596632193901686432324000559808310894426160720641383786052448803950363774600692489884703650985772172000790240510546731003979138288602990029024134375)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow1125, commonRow2, commonRow3, commonRow4, commonRow367, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow372, commonRow629, commonRow1127, commonRow1128, commonRow9, commonRow10, commonRow377, commonRow378, commonRow698, commonRow15, commonRow540, commonRow381, commonRow631, commonRow1047, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow34, commonRow1181, commonRow1526, commonRow38, commonRow39, commonRow398, commonRow1637, commonRow919, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow1182, commonRow769, commonRow60, commonRow1130, commonRow62, commonRow402, commonRow549, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow70, commonRow1132, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow413, commonRow77, commonRow414, commonRow78, commonRow416, commonRow80, commonRow640, commonRow773, commonRow418, commonRow554, commonRow774, commonRow555, commonRow83, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow425, commonRow426, commonRow91, commonRow93, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow112, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow118, commonRow777, commonRow1527, commonRow1135, commonRow643, commonRow439, commonRow881, commonRow129, commonRow1573, commonRow1296, commonRow443, commonRow444, commonRow1686, commonRow132, commonRow563, commonRow565, commonRow708, commonRow1298, commonRow929, commonRow1184, commonRow451, commonRow150, commonRow712, commonRow155, commonRow156, commonRow783, commonRow568, commonRow651, commonRow653, commonRow1140, commonRow786, commonRow654, commonRow456, commonRow168, commonRow169, commonRow172, commonRow174, commonRow572, commonRow573, commonRow656, commonRow183, commonRow184, commonRow657, commonRow186, commonRow187, commonRow189, commonRow1060, commonRow191, commonRow192, commonRow194, commonRow195, commonRow197, commonRow577, commonRow1141, commonRow464, commonRow465, commonRow789, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow581, commonRow582, commonRow207, commonRow209, commonRow791, commonRow211, commonRow723, commonRow724, commonRow725, commonRow220, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1687, commonRow1688, commonRow1689, commonRow1690, commonRow1691, commonRow1692, commonRow1693, commonRow1694, commonRow1695, commonRow1696, commonRow1697, commonRow1698, commonRow1699, commonRow1700, commonRow1701, commonRow1702, commonRow1703, commonRow1704, commonRow1705, commonRow1706, commonRow1707, commonRow1708, commonRow1709, commonRow1710, commonRow1711, commonRow1712, commonRow1713, commonRow1714, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1715, commonRow1716, commonRow1717]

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

end MartonPFR.Certificate.Branch35.R5
