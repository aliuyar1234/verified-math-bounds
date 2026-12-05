import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch36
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
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common68
import MartonPFR.ResolvedData.Common71
import MartonPFR.ResolvedData.Common72

open Convexity

namespace MartonPFR.Certificate.Branch36.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,142,50,85,105,275,379,26,643,119,96,19,5,135,229,30,111,62,4,64,60,403,9,283,284,210,28,8,29,18,645,22,639,98,446,447,448,449,450,451,452,453,426,405,457,460,252,462,459,458,274,61,536,533,20,186,128,368,44,477,66,759,224,155,68,70,156,72,12,73,539,541,35,471,120,86,473,88,478,39,480,124,294,380,381,382,476,479,101,102,103,498,481,47,699,501,646,91,112,14,15,84,16,113,69,122,466,486,488,130,490,557,110,532,45,491,492,493,455,692,108,129,693,694,133,139,140,141,25,117,138,412,413,143,144,406,158,90,487,499,46,227,49,145,390,226,500,154,157,38,502,503,504,80,505,427,546,540,547,534,196,350,171,172,166,454,702,173,37,508,474,475,509,510,520,703,704,514,515,705,706,707,516,517,6,181,178,553,554,521,392,393,522,523,524,525,526,527,220,221,104,528,529,530,295,396,531,535,537,538,542,543,222,544,545,548,167,550,571,551,7,230,100,401,402,17,239,720,71,24,232,408,246,650,555,415,416,684,558,695,696,242,261,559,561,254,257,565,566,256,248,461,251,160,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], [(2,-146028259668322112092085621523594269471880118928348788985298607688651830904029700595643847226276367053998255025720205898209322438553038787617445138268679038574895910747591672886950726378215531746883121297089010212529335164222265167274922760037068338700168482212119929388585562653756501310396719532441836455121623944737870543780977515568179176213203937948932464257324434901385598794073215708175456088119493516169816813766972248882893676909759126849233149796265729534339915174630407825503779258786993244114164361027114097046210500644872603344014506767788537078609309546076411375427627001123305537596551351049478519461044816953331742782332187490762209093161145855802576337013771142813861340816), (1,-90821437732924488747580085802093051492842263495336970850336170574106834302358483077360082734535385613727098848437975129612819948565745598167971867790560719202333908607531398837774625414150195322647489301005823857572597882231411325053555276540790516801978271475695775441167225029802837802438625312670487848021520221187016478887584232119612656691218297147909813753774884510440047255401986525908942433424748667264560116803944868177109604520560263496734673208260273785457184922277249788423828764794278799996504754898184313081506227626547049025182102845792756962015228702275235872659814410495605429961157716281264530729660019714935726963403647674614004529430945523603393046506917171056800665396), (0,23295440498584053538086468251652760931740768772084815055193654322889779259695847652109924221016411504794369854964824748467213730367429864851423456341172486311677113655404577754567280173279232383397618830501543442656842794870807814510147162907274677009728653989585021047583577123610102903718365899597946541766573671973873876453061214587753186799659483639305403156382472201068716813862354887538588550080267604086369572269856252116964102505131314840192639125963615689310039007975421503725837411082467231882370792833634314635523538264415954858547904289129330714195425008944795226550136533894984500205604097097819977850614587378700460157305124471653015693990687329443212768358089189658539659375)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow3, commonRow1126, commonRow4, commonRow368, commonRow6, commonRow7, commonRow370, commonRow8, commonRow538, commonRow539, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow378, commonRow14, commonRow15, commonRow381, commonRow1047, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow35, commonRow1526, commonRow37, commonRow38, commonRow39, commonRow40, commonRow398, commonRow1637, commonRow919, commonRow45, commonRow544, commonRow635, commonRow545, commonRow46, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow67, commonRow68, commonRow70, commonRow71, commonRow638, commonRow73, commonRow408, commonRow74, commonRow409, commonRow413, commonRow77, commonRow78, commonRow639, commonRow416, commonRow80, commonRow640, commonRow418, commonRow554, commonRow555, commonRow83, commonRow86, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow425, commonRow426, commonRow93, commonRow427, commonRow96, commonRow97, commonRow926, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow112, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow118, commonRow560, commonRow1527, commonRow121, commonRow643, commonRow561, commonRow644, commonRow128, commonRow129, commonRow1573, commonRow1296, commonRow1136, commonRow443, commonRow132, commonRow837, commonRow708, commonRow1298, commonRow448, commonRow451, commonRow150, commonRow712, commonRow975, commonRow155, commonRow156, commonRow784, commonRow570, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow174, commonRow175, commonRow573, commonRow183, commonRow184, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow462, commonRow197, commonRow577, commonRow463, commonRow1141, commonRow465, commonRow789, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow1576, commonRow722, commonRow207, commonRow209, commonRow791, commonRow211, commonRow724, commonRow480, commonRow220, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1718, commonRow1719, commonRow1720, commonRow1721, commonRow1722, commonRow1723, commonRow1724, commonRow1725, commonRow1726, commonRow1727, commonRow1728, commonRow1729, commonRow1730, commonRow1731, commonRow1732, commonRow1733, commonRow1734, commonRow1735, commonRow1736, commonRow1737, commonRow1738, commonRow1739, commonRow1740, commonRow1741, commonRow1742, commonRow1743, commonRow1744, commonRow1745, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1746, commonRow1747, commonRow1717]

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

end MartonPFR.Certificate.Branch36.R5
