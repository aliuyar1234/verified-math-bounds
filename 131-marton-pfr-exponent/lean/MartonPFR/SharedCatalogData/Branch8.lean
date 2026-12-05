import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch8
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
import MartonPFR.ResolvedData.Common12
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

open Convexity

namespace MartonPFR.Certificate.Branch8.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,17,12,18,142,50,85,84,295,711,96,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,27,28,29,3,437,438,439,22,44,440,526,700,645,639,446,447,448,452,453,426,131,712,459,558,458,294,145,455,456,405,457,239,454,460,252,20,450,449,462,62,110,701,518,461,463,464,465,130,160,692,186,128,368,396,224,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,102,66,103,100,274,481,4,498,490,14,15,16,113,57,55,114,59,116,167,42,485,69,122,90,45,466,486,487,488,81,80,93,126,127,451,539,547,491,492,493,129,693,694,132,64,133,139,140,141,25,117,138,561,557,538,542,548,412,413,246,247,650,651,390,226,500,154,91,157,47,38,501,502,503,504,655,656,657,658,659,143,505,427,61,546,540,534,541,196,350,675,683,171,172,166,173,37,508,474,227,475,241,713,407,408,703,704,514,515,714,104,715,6,213,181,716,717,516,517,521,392,393,82,401,402,220,221,527,642,529,530,499,531,532,533,535,536,537,543,222,544,545,550,551,230,553,554,555,71,415,416,24,153,232,519,708,709,520,556,718,684,441,11,695,696,240,242,261,559,245,254,562,257,685,563,565,686,566,248,699,251,223,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,258,422,688,256,260,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2], [(2,-40174256542673368774646532431671360919340626151547105692780528945535656466698878782511684412828605668944869079790564518096342131650901294929898380840719823945198236757845492287129459224705835787351843019761685150641185977491160930350463458181400095673179209755367201836993529453169165866984131397581892561929054495555310058652866141614703357414040781244190385029977283444007418345612630420850057236101640746040425482497774366097561671831390787854052807737544481123958341856398755419102967077282061143738992576871198405957497696069647352688139200356256049702551600466349644014970505201385278500979946422225973704085716077955393432385583895954263379947872213764906200803076387483563021364134311806645233905042834562412440855445708328666), (1,-1873449471676132996141798824455237825005502438812315673333238327285830604934915710120996757455978242453953086446824784446814841235180337994390220351257826651466359494771752213012272828989788110303088992195039261226754941034138856405755593168420717700961296444666357510765562122519676208640389494604993551985936145625552743975343881436021483901036312157869269563955481793309517635701998490645778735542195950787461897403823295582290595416886780655295036856999149877311152573821342768024294013666609634937841025249981348091162179179113809805313511682739715598088438261764327802981217068088988602542846870669730018828007965353741210034650428054204541187814398413073774204402197611754239228072423270019651553508719717181062491079459545094), (0,1479581454132510008654929627567341745670532964498317650982005338694746071333054141615959022134015456574919676856885400658213478222735955032572803308041238388907040307716775614560268885604771021359673549808554376027279218865709626019130924728903848049193494004207711626921247198494710057406801980759768012795513183415518447957011742349648716697860997576529227926825695386024074697214772608530189965831861565663770966167752045295623138670380537885564388149993051023100198785621966550667849907735182104003664791751850051431498311764269019174714502047200270523659830428884457250020874490090226324393606222870282399153482385155622649202475744499178736083338490526955266873446101841872224754516669954078755362176078865081724307584086675000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow365, commonRow3, commonRow695, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow371, commonRow372, commonRow629, commonRow9, commonRow10, commonRow377, commonRow696, commonRow697, commonRow13, commonRow378, commonRow379, commonRow698, commonRow15, commonRow16, commonRow540, commonRow381, commonRow18, commonRow631, commonRow19, commonRow20, commonRow633, commonRow21, commonRow23, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow36, commonRow37, commonRow543, commonRow699, commonRow393, commonRow39, commonRow395, commonRow44, commonRow634, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow56, commonRow57, commonRow60, commonRow62, commonRow403, commonRow549, commonRow404, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow73, commonRow408, commonRow74, commonRow700, commonRow701, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow639, commonRow80, commonRow703, commonRow82, commonRow553, commonRow704, commonRow418, commonRow423, commonRow89, commonRow424, commonRow641, commonRow91, commonRow93, commonRow557, commonRow95, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow111, commonRow112, commonRow113, commonRow117, commonRow119, commonRow121, commonRow122, commonRow123, commonRow644, commonRow440, commonRow128, commonRow705, commonRow443, commonRow444, commonRow706, commonRow646, commonRow565, commonRow707, commonRow708, commonRow709, commonRow146, commonRow147, commonRow710, commonRow149, commonRow711, commonRow451, commonRow150, commonRow152, commonRow712, commonRow154, commonRow155, commonRow713, commonRow714, commonRow156, commonRow715, commonRow159, commonRow651, commonRow455, commonRow653, commonRow716, commonRow164, commonRow166, commonRow717, commonRow654, commonRow456, commonRow718, commonRow168, commonRow169, commonRow171, commonRow172, commonRow173, commonRow572, commonRow176, commonRow719, commonRow573, commonRow177, commonRow656, commonRow720, commonRow657, commonRow186, commonRow576, commonRow187, commonRow191, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow577, commonRow199, commonRow721, commonRow200, commonRow464, commonRow203, commonRow204, commonRow205, commonRow466, commonRow206, commonRow659, commonRow660, commonRow580, commonRow722, commonRow209, commonRow211, commonRow584, commonRow213, commonRow723, commonRow724, commonRow661, commonRow217, commonRow218, commonRow725, commonRow219, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow251, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow279, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow727, commonRow728, commonRow729, commonRow730, commonRow731, commonRow732, commonRow733, commonRow734, commonRow735, commonRow736, commonRow737, commonRow738, commonRow739, commonRow740, commonRow741, commonRow742, commonRow743, commonRow744, commonRow745, commonRow746, commonRow747, commonRow748, commonRow749, commonRow510, commonRow750, commonRow751, commonRow752, commonRow753, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow340, commonRow341, commonRow342, commonRow344, commonRow527, commonRow346, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow754, commonRow755, commonRow756, commonRow757, commonRow758, commonRow759]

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

end MartonPFR.Certificate.Branch8.R5
