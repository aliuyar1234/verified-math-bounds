import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch44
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
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common76
import MartonPFR.ResolvedData.Common77
import MartonPFR.ResolvedData.Common78
import MartonPFR.ResolvedData.Common79

open Convexity

namespace MartonPFR.Certificate.Branch44.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,142,50,85,5,6,726,727,18,105,275,379,3,643,119,96,19,135,229,30,111,9,283,284,210,27,28,29,22,44,440,639,645,744,745,405,446,447,448,449,450,451,452,453,426,454,459,558,458,457,239,98,460,252,62,110,462,537,536,461,463,464,465,20,186,128,368,455,692,46,108,151,178,691,155,68,70,156,72,12,73,539,541,35,471,120,86,473,88,47,474,395,475,227,478,477,39,480,124,294,380,381,382,476,479,101,102,66,103,274,61,4,60,533,498,481,699,38,646,502,37,508,501,490,14,15,84,16,113,57,55,114,59,116,545,69,122,90,45,466,486,487,488,81,80,93,126,127,547,491,492,493,129,693,694,131,132,64,133,130,427,546,139,140,141,25,117,138,412,403,413,143,144,406,158,49,145,390,226,500,747,748,154,91,157,503,504,505,196,350,535,750,675,683,171,172,166,702,742,743,173,174,175,176,177,509,510,408,755,756,514,515,729,730,516,517,181,518,389,391,392,393,522,523,524,525,526,527,401,402,220,221,104,528,529,530,295,499,396,531,532,534,538,540,542,543,222,544,548,167,550,655,571,681,193,194,195,556,551,553,554,555,71,230,82,24,17,153,232,415,416,684,557,441,11,695,696,242,261,559,561,562,257,685,563,565,686,566,248,560,251,584,603,570,578,598,609,579,593,594,597,585,588,587,595,596,574,575,599,600,591,592,601,602,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-2796362474504109940533253377784531706558290484326476966297637183904346631343935700999896787665463955341480837237340793804255130044711962666511877656357744209166818392244333884548978005530093283046705876512704150881415131200283786882499041212508611806326625252571406482632840743212978826949421170038784029529842001567136909438132426211465579531437300116089906592691403588015332662047304576089081890006215136379171012462528633941059045583875674615429633675185986083365530257944339828513254909834592952529522569773965136105641835188947035494236485374922724217199051484531785224100985567472596548870876370752783699854061534444507097367667863854046942701145392331828214224442893795381653508845962472893590232704732114232096270), (1,-2727752159368108532163901268087623578295420367753206500449942764287721005102867389009203903577270902500173774370247874521152582564880176333267162269001664702552382436332079052289053245038507365718097384437727432657578772783867797006820704053927789583438226855009809643857078976955209268477177396096366880324110248049377927931024501737063600249234123870195997358260728209826384578151403178342276442492381548747755476652516237945816603924233587238285068320853966095731880657709222788121724243041353107052137589378212012871046072814592750322848942572335815962647459618724820993712520614834723732578588474565994899042701319156713092009251827281521568058640205476522760447912347227653650464276365852283739520213635292328041609), (0,478856836954615619850835304233254622531899625249193824266490659852570355422785482344096134489532892071305379224175837661272406223632865815637546398191154552529728476036428639630982457854538813431342531432949763788603163096555510726666709539166533869290633953812350553288116154775945422661974005869276427025127705050722165426487229414741220895688827756280201023876172015609663835351783156762777624989935996361760255321080107471842640130774984559724179505049490396967605915509672981638756393260839727334227047602766081865093683702007439848495774960703326823585649305580597132066707055250607777172939744439980505072481019124970401505431209642747689881517971146394136581679786853818159445682265611813668073337820422669685000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow3, commonRow826, commonRow1126, commonRow4, commonRow368, commonRow6, commonRow8, commonRow538, commonRow539, commonRow372, commonRow1127, commonRow1128, commonRow9, commonRow10, commonRow11, commonRow377, commonRow12, commonRow697, commonRow378, commonRow379, commonRow698, commonRow15, commonRow17, commonRow1784, commonRow1781, commonRow19, commonRow21, commonRow828, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow388, commonRow389, commonRow542, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow34, commonRow1181, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow44, commonRow634, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow767, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow769, commonRow60, commonRow1130, commonRow62, commonRow549, commonRow64, commonRow66, commonRow70, commonRow771, commonRow1132, commonRow550, commonRow71, commonRow638, commonRow1095, commonRow73, commonRow772, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow1455, commonRow416, commonRow80, commonRow834, commonRow773, commonRow418, commonRow554, commonRow83, commonRow422, commonRow877, commonRow556, commonRow89, commonRow90, commonRow424, commonRow425, commonRow426, commonRow91, commonRow93, commonRow427, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow105, commonRow429, commonRow107, commonRow108, commonRow430, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow1527, commonRow778, commonRow1295, commonRow1135, commonRow121, commonRow1520, commonRow835, commonRow1456, commonRow972, commonRow440, commonRow1296, commonRow443, commonRow444, commonRow135, commonRow565, commonRow708, commonRow1138, commonRow647, commonRow648, commonRow838, commonRow148, commonRow649, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow158, commonRow160, commonRow1140, commonRow1096, commonRow786, commonRow456, commonRow168, commonRow169, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow719, commonRow573, commonRow182, commonRow183, commonRow720, commonRow458, commonRow1013, commonRow657, commonRow186, commonRow187, commonRow189, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow200, commonRow1142, commonRow464, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow1576, commonRow581, commonRow582, commonRow209, commonRow469, commonRow211, commonRow215, commonRow725, commonRow1888, commonRow1749, commonRow1832, commonRow222, commonRow223, commonRow225, commonRow1787, commonRow1833, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow1531, commonRow587, commonRow1834, commonRow1889, commonRow1890, commonRow1838, commonRow1891, commonRow1840, commonRow1892, commonRow1842, commonRow1893, commonRow1894, commonRow1845, commonRow1895, commonRow1896, commonRow1848, commonRow1897, commonRow1850, commonRow1898, commonRow1899, commonRow1853, commonRow1900, commonRow1901, commonRow1856, commonRow510, commonRow1902, commonRow1858, commonRow1903, commonRow1904, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534]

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

end MartonPFR.Certificate.Branch44.R5
