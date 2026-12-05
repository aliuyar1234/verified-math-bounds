import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch38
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
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common58
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common71
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common73
import MartonPFR.ResolvedData.Common74

open Convexity

namespace MartonPFR.Certificate.Branch38.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,643,119,96,229,30,111,19,9,283,284,210,29,18,26,27,22,44,440,645,105,639,446,447,448,452,453,426,85,454,50,405,457,451,449,460,252,450,462,62,110,459,458,274,61,536,533,537,3,455,160,692,20,186,128,368,5,224,46,108,151,178,691,155,68,70,156,72,12,73,239,35,720,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,102,66,103,98,100,534,548,47,699,501,646,4,60,275,498,490,14,15,84,16,113,57,55,114,59,116,545,69,122,90,45,466,486,487,488,427,540,481,557,558,8,544,546,81,80,93,126,127,539,532,491,492,493,129,693,694,131,132,64,133,130,139,140,141,25,117,138,547,542,412,403,413,143,144,406,158,461,145,746,222,246,247,650,651,227,49,390,226,500,154,91,157,38,502,503,504,135,505,541,196,350,675,683,171,172,166,702,173,174,175,176,177,37,508,474,475,241,713,509,510,408,464,703,704,514,515,705,706,707,516,517,6,181,721,722,518,520,521,392,393,82,522,523,524,525,526,527,401,402,220,221,28,104,528,529,530,295,499,396,531,535,538,543,167,550,655,571,551,7,230,553,554,555,71,415,416,24,17,153,232,684,441,695,696,242,261,559,561,254,257,685,563,565,686,566,256,149,248,251,570,578,579,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-3329003831521198847240487220738298077351125128472340907847956825233799101778751283870814756734725313457120702898120829076503490550742552888151137704764215312114942409587722152497649855470691499617727553544195493229842271360719719754085741952830930487700868154729289388645235661135399975297165870872743648171779779594611278213657074410259063565582658425193724259435701779743121171459462815576141988190727750433978471775116549752604018535586882079966070230681448703635224899301330878972023576181003110100512129824087385165170495266982878097939270589896648833706626596572588493123918635191281950629721176138677947680785041020249594363520632800708365966622252315478369042573424513132313328036002633324227439988537216114), (1,-2480393812297080100999493357069018867929715511090793311322301264058048286723930467176615504194187530725715957057081573367525890254422986852733417040296977682664175068475643499976809795596908824405240660847385649570137755669261077612579577506523437290304470668114087938171377567662800150972406883662993696324526268020679987564077795845126269695536931720865230235717585420884794903325992139407775634126337886841776450051210748938531945006072481171712766861673529128962878224464130523463683393172709627595635434418868075706815868895460754248428995932143627322864022599372070770795854231687598842970655297947812230328933699628613741562326833276898831254362673514162345722933121819906824543310483622243192790964600707695), (0,550981830984291004411180294685672150074015923750573243995644208849315425909977610455483630183972567274744776332382352448265355411795110524556483974878544383145238027878637476469091656627984630484687807211172985687572997061173017782550307617479505156951537564900892882220061468039273476502130582831535065455096817554807893794341171176301778882042334182244956612020739273030764238225143752085612621040317413915274340461532024448557674352741277318799693996085050003047658060389041953415168852980969561221239454297329863539218082663970493108116660853864096433242122690715163914400525025631680999088278734402177862535383737521558702567224413933702101149537645734133452018894702629332851580811870858740956603149353535000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow4, commonRow6, commonRow8, commonRow539, commonRow372, commonRow9, commonRow10, commonRow377, commonRow12, commonRow378, commonRow14, commonRow15, commonRow17, commonRow540, commonRow381, commonRow18, commonRow1047, commonRow1781, commonRow633, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow829, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow1009, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow831, commonRow1357, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow1782, commonRow47, commonRow49, commonRow51, commonRow53, commonRow54, commonRow547, commonRow548, commonRow1129, commonRow56, commonRow769, commonRow60, commonRow1392, commonRow62, commonRow549, commonRow404, commonRow64, commonRow922, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow638, commonRow73, commonRow772, commonRow408, commonRow74, commonRow700, commonRow409, commonRow1134, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow639, commonRow416, commonRow80, commonRow640, commonRow773, commonRow418, commonRow554, commonRow774, commonRow555, commonRow422, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow641, commonRow425, commonRow426, commonRow91, commonRow93, commonRow427, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow103, commonRow105, commonRow429, commonRow108, commonRow109, commonRow433, commonRow111, commonRow115, commonRow558, commonRow117, commonRow119, commonRow777, commonRow560, commonRow1527, commonRow121, commonRow122, commonRow1259, commonRow643, commonRow644, commonRow881, commonRow128, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow563, commonRow565, commonRow708, commonRow709, commonRow146, commonRow147, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow975, commonRow154, commonRow155, commonRow156, commonRow783, commonRow161, commonRow786, commonRow654, commonRow456, commonRow168, commonRow169, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow656, commonRow180, commonRow183, commonRow575, commonRow1013, commonRow657, commonRow186, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow658, commonRow195, commonRow197, commonRow198, commonRow577, commonRow721, commonRow200, commonRow464, commonRow787, commonRow465, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow580, commonRow581, commonRow582, commonRow208, commonRow209, commonRow211, commonRow215, commonRow723, commonRow725, commonRow220, commonRow1749, commonRow222, commonRow223, commonRow225, commonRow1750, commonRow1751, commonRow1752, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow274, commonRow275, commonRow277, commonRow279, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1753, commonRow1754, commonRow1755, commonRow1722, commonRow1756, commonRow1757, commonRow1758, commonRow1759, commonRow1760, commonRow1761, commonRow1762, commonRow1763, commonRow1764, commonRow1765, commonRow1766, commonRow1767, commonRow1768, commonRow1769, commonRow1770, commonRow1771, commonRow1772, commonRow1773, commonRow1774, commonRow1775, commonRow510, commonRow1776, commonRow1777, commonRow1778, commonRow1779, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow754, commonRow1746, commonRow1780, commonRow1717]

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

end MartonPFR.Certificate.Branch38.R5
