import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch43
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common73
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common75
import MartonPFR.ResolvedData.Common76
import MartonPFR.ResolvedData.Common77
import MartonPFR.ResolvedData.Common78

open Convexity

namespace MartonPFR.Certificate.Branch43.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,142,50,85,643,119,96,19,5,135,229,30,111,62,4,64,3,60,105,275,403,9,283,284,210,26,27,28,8,29,18,437,438,439,645,22,639,98,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,454,239,110,462,537,536,461,463,464,465,294,130,295,186,368,224,455,692,46,108,151,178,691,561,61,427,531,540,155,68,70,156,72,12,73,539,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,100,274,533,498,481,699,37,646,508,47,501,490,14,15,84,16,113,57,55,114,59,116,545,69,122,90,45,466,486,487,488,81,80,93,126,127,547,491,492,493,129,693,694,132,133,158,546,139,140,141,25,117,138,412,413,143,144,145,746,222,227,49,390,226,500,154,38,502,503,504,124,655,656,657,658,659,505,20,196,350,535,675,683,171,172,166,173,474,475,509,510,386,387,514,515,729,730,516,517,6,181,518,520,553,554,521,392,393,401,402,220,221,529,530,499,396,532,534,538,542,543,544,548,167,550,571,408,123,7,551,230,71,91,415,416,82,24,17,153,232,556,555,684,557,558,441,695,696,242,261,559,254,562,257,685,563,565,686,566,248,251,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-9807139827107605154482873137543769417105778006246571355645791679117280063910946277736829329118585439558276958117598787460582054883360669333554114011200487419312548186617966741530501205283026455047960629769687869685378523442952240989913992792497289910298372433176044541629043433856481221559985383254870658499242456431618025768242359961792867604277366375340367407675452571096039583045790247709219615903759154469690909992307088927234404022622966375506880752582937933961345370955928060687603392445968333204148324883909269243482244985424543273963048831145542792453963649929371624015124912295552855636216921555935871723345961497824750514844141951480873896622317743016831207648613846267964952858179553030848309911027071185677939200352514755789128712450003245936), (1,-7665221331484164695824891483185563963439234871891495572376082969487431246264381341434701649486574618176866751746943710242842678511404568544451907970864852884625615075920012225639891064496123031296134137926075343595043589262636979349484945695152080872909553828492547763698939791135806659673568118254038742600093303016859206710677588539645431455692261337848338670107508272878905240504204498306514167596732405320248769897028338080508922037324168212496305901630455196276568820133438559305653928418950150984269166435136316182223030465292315246199090305565228743002178749379026599667282744708920640918816850769914740204938319894552559628137750841772245828682811846881202802859422782063784192825243519544154350401772726606055271613502302321308923894173440553034), (0,1639139096027079140077369214335221411879252351327024939244138805854685413359599987874457960374205702789376208172911131964882539887980617037576267157661387049517041618608444584090836654593951158046705525700207942035361051089089810469546205744408811162525232880080446653495225444943403991380576013799712155966205915248854562989469908581907790965128013855250052675248899024271458435423696782192218818172147618350929977376051857269616135274514867549305759638353749226495903989222654414845555772799479268047112918310159595998797134245514769359608397050425006188476601997777615728785420384236915017293548737469001517350886441579265265328756552772813516715604087543559000523853526729702468506300571122245410456531294128895960760282221796238454982205712314721875)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow761, commonRow3, commonRow4, commonRow368, commonRow6, commonRow7, commonRow370, commonRow8, commonRow538, commonRow539, commonRow371, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow378, commonRow14, commonRow379, commonRow15, commonRow17, commonRow630, commonRow1784, commonRow1781, commonRow19, commonRow20, commonRow383, commonRow384, commonRow828, commonRow541, commonRow1863, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow763, commonRow33, commonRow1181, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow44, commonRow634, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow767, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1129, commonRow769, commonRow921, commonRow60, commonRow62, commonRow404, commonRow63, commonRow64, commonRow65, commonRow66, commonRow70, commonRow771, commonRow550, commonRow71, commonRow73, commonRow74, commonRow409, commonRow1134, commonRow412, commonRow551, commonRow413, commonRow77, commonRow414, commonRow416, commonRow80, commonRow834, commonRow82, commonRow418, commonRow554, commonRow83, commonRow422, commonRow86, commonRow556, commonRow423, commonRow89, commonRow424, commonRow91, commonRow93, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow105, commonRow429, commonRow107, commonRow432, commonRow109, commonRow111, commonRow113, commonRow434, commonRow558, commonRow117, commonRow119, commonRow560, commonRow1527, commonRow121, commonRow122, commonRow1219, commonRow1831, commonRow439, commonRow881, commonRow440, commonRow128, commonRow1296, commonRow443, commonRow708, commonRow1012, commonRow647, commonRow146, commonRow838, commonRow649, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow158, commonRow160, commonRow455, commonRow164, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow183, commonRow720, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow462, commonRow197, commonRow198, commonRow577, commonRow200, commonRow1142, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow1576, commonRow581, commonRow582, commonRow209, commonRow211, commonRow213, commonRow480, commonRow725, commonRow1749, commonRow222, commonRow223, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1753, commonRow1864, commonRow1865, commonRow1866, commonRow1756, commonRow1867, commonRow1868, commonRow1869, commonRow1870, commonRow1871, commonRow1872, commonRow1873, commonRow1874, commonRow1875, commonRow1876, commonRow1877, commonRow1878, commonRow1879, commonRow1880, commonRow1807, commonRow1881, commonRow1882, commonRow1775, commonRow510, commonRow1883, commonRow1777, commonRow1884, commonRow1885, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1815, commonRow1886, commonRow1887]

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

end MartonPFR.Certificate.Branch43.R5
