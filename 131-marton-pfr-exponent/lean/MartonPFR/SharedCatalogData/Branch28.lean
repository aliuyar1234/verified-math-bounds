import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch28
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
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common61
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63

open Convexity

namespace MartonPFR.Certificate.Branch28.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,643,119,96,19,5,135,139,171,172,229,30,111,84,105,275,403,60,9,283,284,210,26,27,28,8,29,22,44,440,526,700,645,639,98,446,447,448,449,450,451,452,453,426,454,459,558,458,405,457,460,252,462,62,110,701,518,461,463,464,465,20,186,128,368,224,46,108,151,178,691,155,68,70,3,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,274,481,47,699,501,646,14,15,16,113,57,55,114,59,116,537,545,530,69,122,490,557,427,544,546,81,80,93,126,127,45,491,492,493,129,693,466,694,131,132,64,133,90,487,130,140,141,25,117,138,547,542,548,412,413,143,144,406,158,499,227,49,145,390,226,500,154,91,157,38,502,503,486,504,124,505,534,541,223,196,350,4,498,675,683,166,702,173,174,175,176,177,37,508,474,475,509,510,408,386,387,682,514,515,729,730,705,706,707,516,517,660,661,208,455,521,392,393,733,734,401,402,220,221,523,104,525,528,529,295,692,396,531,532,533,535,536,488,538,539,540,543,222,167,550,655,758,520,551,7,553,554,555,239,230,720,681,71,556,181,24,153,232,82,708,709,415,416,684,441,11,695,696,61,242,261,559,245,561,562,257,685,565,686,566,256,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1], [(2,-728655570116091049911351166500146447370081006427790058536094672875330135930239908977994477330330896397662422868321120410925417896401515576192240181583729419305887760310437603219772708618622142640811464993152662793212559090965755657592411872053267937069684644084849220822508957447142285775657668323960655646691176685222014189449670108310383058442152827514593616746303375786673817425346012154477143496938572671128103113684552242633321745942460097137442772979790475123394897701014602720314578025449698758265816149967503616668417721577282815188337609398488110561134232618636900510390529905397089025010003507322321386321160986853773602432009977351825986020073248014125861184842816978637097312858221055814565684157490242085078391021673629237566), (1,-265450181028716664465337264414095049578044287265449901825108846558828072362903020105833615804103209181859270038657902349042880752675553101796902401311246287373105576980825438288145807986247421816891545968932616275725082627810730084386201911496203188691890658860820977410485536503096603640782652548209658685097419770215598602526758545656412872613775233561003635056474097605726075823437833193014636631868893327093929684168632296812976734323042170184398964496630983413396258862169428975922364105481640129911432107370330582242621794130745473126129124439900262689830482722246319363932184184383081002097261063091972603118505175773148949082232776758451404613008624159759078555529288150775836009341669467885276751157582795749099384110567378246285), (0,96047093198793442911156090124878447352753204145977156890941305852624569653125767038874958336724730228522243170111094476651390074151872590561940369532567726547598603516003255616134783663969890361835229332276519680280862053864623136306342597492399281769776153823702574444381278119629771111926419796103944435875540240297082685434793345991184888910020654670289578940997722096241644322422838232756464641557347696895761377971486911523709002015646508282591053194131435588085044807289695184198672121695948970844209271473491025985583467525660900517588709518713685615133227699527920096402067590223299934252655071780226864486898253985303583199536413283936439437827489253896560330805209673783905256525482955857905370384819612742483039522489223845200)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow4, commonRow368, commonRow369, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow629, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow12, commonRow697, commonRow378, commonRow379, commonRow15, commonRow540, commonRow762, commonRow381, commonRow18, commonRow631, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow398, commonRow1357, commonRow44, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow63, commonRow64, commonRow66, commonRow68, commonRow69, commonRow770, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow638, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow413, commonRow77, commonRow414, commonRow552, commonRow416, commonRow80, commonRow834, commonRow640, commonRow773, commonRow418, commonRow555, commonRow84, commonRow878, commonRow556, commonRow423, commonRow89, commonRow879, commonRow90, commonRow91, commonRow93, commonRow427, commonRow96, commonRow926, commonRow776, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow111, commonRow115, commonRow558, commonRow117, commonRow119, commonRow777, commonRow1492, commonRow1295, commonRow121, commonRow643, commonRow880, commonRow1520, commonRow123, commonRow439, commonRow881, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow779, commonRow973, commonRow138, commonRow565, commonRow141, commonRow708, commonRow144, commonRow709, commonRow838, commonRow451, commonRow150, commonRow152, commonRow712, commonRow975, commonRow154, commonRow155, commonRow156, commonRow158, commonRow160, commonRow651, commonRow653, commonRow786, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow719, commonRow573, commonRow182, commonRow183, commonRow657, commonRow186, commonRow576, commonRow187, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow199, commonRow464, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow582, commonRow209, commonRow791, commonRow211, commonRow212, commonRow215, commonRow724, commonRow480, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1459, commonRow1494, commonRow1495, commonRow1521, commonRow1497, commonRow1498, commonRow1499, commonRow1500, commonRow1501, commonRow1502, commonRow1503, commonRow1470, commonRow1504, commonRow1505, commonRow1506, commonRow1507, commonRow1508, commonRow1509, commonRow1510, commonRow1478, commonRow1522, commonRow1511, commonRow1512, commonRow1513, commonRow510, commonRow1514, commonRow1515, commonRow1516, commonRow1517, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1523, commonRow1518, commonRow1524, commonRow1525, commonRow1519]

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

end MartonPFR.Certificate.Branch28.R5
