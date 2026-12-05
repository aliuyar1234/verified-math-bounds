import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch37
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
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common71
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common73
import MartonPFR.ResolvedData.Common74

open Convexity

namespace MartonPFR.Certificate.Branch37.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,142,50,85,643,119,96,229,30,111,19,9,283,284,210,26,275,27,28,8,29,18,22,440,700,60,645,105,639,98,446,447,448,452,453,426,454,405,457,451,449,460,252,450,462,62,110,701,518,459,458,274,61,536,533,294,130,295,20,186,128,368,46,108,151,178,691,155,68,70,3,156,72,12,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,66,103,481,699,5,38,646,502,47,501,4,498,490,14,15,84,16,113,57,55,114,59,116,537,545,69,122,90,45,466,486,487,488,81,80,93,126,127,539,532,491,492,493,455,692,129,693,694,131,132,64,133,158,139,140,141,25,117,138,412,403,413,143,144,427,546,224,246,247,650,651,499,227,49,145,390,226,500,154,91,157,503,504,135,505,540,547,534,541,196,350,675,683,171,172,166,702,173,174,175,176,177,37,508,474,475,241,713,509,510,123,514,515,729,730,516,517,389,391,208,521,392,393,82,401,402,220,221,10,529,530,396,531,535,538,542,543,222,544,548,167,550,655,571,408,7,551,230,100,553,554,555,461,464,239,720,71,415,416,181,24,17,153,232,708,709,520,684,557,558,441,695,696,685,240,697,698,242,261,559,561,254,257,136,563,565,686,566,256,248,251,160,570,578,579,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,245,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-143801385059464003460702429163718772882896806085447878259954660100992030323328032279568059139935308870971581794781803707665559735340897598431879890578950381509237939155907244492146158319798338431001286814040309808169045874108645789792407114614694223181218687480612917366883052337589958270783071018476636386457025468507661792802751064386039841361245933970516469797209033005503355283788411141292385413503788081281054370304548471313724276369246249846160069005870447781957546827274697591631830655472433162722860943303445828424199708569468144932971502681762157310520309429965594447031177837928513288700262595526081087188634983284692535275993859975407292095183048203709980725141949856607970196516886285567249385381272736116), (1,-104879541459352298649896558203874378649791720679821601323274048815242407113153054106852033437543278999293520405039240700343719997223990704884206626479394426813236334458735303607983572684135045504876611945182102094780158894649143720552623011789109920944353788960881949207098323829375294567402092308448457552818007817267600857613793624799113746054670310603415786016327975061410056068794226469603360876980013532241721390735498062737249550269039039278398149363089585753168670761602313782816866678931380296546133684682301793091379892317360723381853290215933277438041890026496426081643322524010304950471407653079381951293131709623419588460068314061532936846857137025887236965097554410795023814633721375561079021805484337063), (0,23692219655684004650855292010147713772724208872908746560550638363574368795226918181173538550597368762807854629716629697370235901908485405798811345713386066418774356880931193166840975260903193151990564403988591716026656500069668928975639072878749110529656349198977372668086249791337603464219351027901066981503783894708551240814729932761431559628375175356952525104525953195322022143113441634423390568939820576623922083979994134684670647542485693575320228049282518842032870788262251762211502636627567697668948477678179779520978289208464818261165520984584274515870512393436055892292525012476542881991833581102799562975502926098062283103482656641795232891374932527464353382054438094642235131375562548941857021096568850625)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow761, commonRow3, commonRow4, commonRow6, commonRow8, commonRow538, commonRow539, commonRow372, commonRow629, commonRow9, commonRow376, commonRow10, commonRow377, commonRow12, commonRow378, commonRow14, commonRow15, commonRow540, commonRow381, commonRow18, commonRow631, commonRow1047, commonRow20, commonRow21, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow33, commonRow34, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow44, commonRow919, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow768, commonRow56, commonRow57, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow64, commonRow922, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow638, commonRow73, commonRow772, commonRow408, commonRow74, commonRow700, commonRow409, commonRow551, commonRow413, commonRow77, commonRow416, commonRow417, commonRow80, commonRow834, commonRow773, commonRow418, commonRow555, commonRow83, commonRow877, commonRow878, commonRow556, commonRow423, commonRow89, commonRow90, commonRow641, commonRow91, commonRow93, commonRow1052, commonRow96, commonRow97, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow435, commonRow119, commonRow777, commonRow560, commonRow1527, commonRow121, commonRow1219, commonRow881, commonRow440, commonRow128, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow135, commonRow138, commonRow1528, commonRow565, commonRow837, commonRow708, commonRow146, commonRow147, commonRow838, commonRow782, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow975, commonRow154, commonRow155, commonRow156, commonRow158, commonRow651, commonRow653, commonRow786, commonRow456, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow174, commonRow175, commonRow572, commonRow176, commonRow573, commonRow183, commonRow574, commonRow458, commonRow657, commonRow186, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow462, commonRow197, commonRow198, commonRow577, commonRow578, commonRow721, commonRow200, commonRow464, commonRow787, commonRow465, commonRow789, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow581, commonRow582, commonRow209, commonRow211, commonRow724, commonRow480, commonRow725, commonRow220, commonRow1749, commonRow222, commonRow223, commonRow225, commonRow726, commonRow1750, commonRow1751, commonRow1752, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow274, commonRow275, commonRow277, commonRow279, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow1753, commonRow1754, commonRow1755, commonRow1722, commonRow1756, commonRow1757, commonRow1758, commonRow1759, commonRow1760, commonRow1761, commonRow1762, commonRow1763, commonRow1764, commonRow1765, commonRow1766, commonRow1767, commonRow1768, commonRow1769, commonRow1770, commonRow1771, commonRow1772, commonRow1773, commonRow1774, commonRow1775, commonRow510, commonRow1776, commonRow1777, commonRow1778, commonRow1779, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow754, commonRow1746, commonRow1780, commonRow1717]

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

end MartonPFR.Certificate.Branch37.R5
