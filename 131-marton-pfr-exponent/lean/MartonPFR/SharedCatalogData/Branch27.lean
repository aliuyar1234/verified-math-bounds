import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch27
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
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common61
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63

open Convexity

namespace MartonPFR.Certificate.Branch27.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,17,12,18,142,50,85,643,119,96,171,84,172,229,30,111,5,105,275,403,60,19,9,283,284,210,26,27,28,8,29,22,440,645,639,98,446,447,448,449,450,451,454,459,558,458,405,457,460,252,426,453,452,462,62,110,461,463,464,465,294,130,295,20,186,128,368,224,46,108,151,178,691,155,68,70,3,156,72,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,274,481,47,699,501,646,14,15,16,113,57,55,114,59,116,537,545,530,69,122,466,486,135,488,490,557,427,544,546,81,80,93,126,127,45,491,492,493,129,693,694,131,132,64,133,90,487,139,140,141,25,117,138,547,542,548,412,413,143,144,406,158,227,49,145,390,226,500,154,91,157,38,502,503,504,124,505,534,541,499,223,196,350,4,498,675,683,166,702,173,174,175,176,177,37,508,474,475,509,510,408,682,703,704,514,515,705,706,707,516,517,6,181,518,721,722,520,455,521,392,393,401,402,220,221,529,692,396,531,532,533,535,536,538,540,543,222,167,550,655,758,681,551,553,554,555,239,230,720,539,407,71,556,24,153,232,7,82,246,650,415,416,684,441,695,696,11,61,242,261,559,245,561,562,257,685,565,686,566,256,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-11867296337998823923986359697776268740033239757035799359643485138276091226745197510683959477187982983222116158514158998886076947334968452630745600577040585007543198447018075480106418368068981374416803136300617135959543630615700894291830212176226849042510942571786324335236451569624422988381456695937136027660753856480544494395614478616667377215215978279556028704370323823804822610910519308855693262751542445924116274237853762367726153376140392064054500402151884353190801575994745319797689924034830378647913006160469820309750253841480583702211388158605169950576889394620285577047231047033941008549466883464607340840394715986349390770540236154372507952881855955902467806335182712534881387748422724736656106371231141668606097218356279528607100938), (1,-4283077815093036564696625771296316829978362210373723496809223579955692067116962608825225958047865493571604456802767723781707443544241692666086197653994962706268413516609459862797865584655320930127212353311580154656168909042241854561348431006333270182884576161379633314709431776010033897406361968460070000840591090480621018704252592913922176818224754361952958483785153060482720615295578683162580782993798334948239284266098313805235244883567469686912982640047572852744214231066157937119716611516084228344209230642974835252438783591987419334361402904203828552168420513900641005388264912812050207921648117783099908009019727438130812237544838691494437653037985449048108439365153863741877605517743268929427625385357691908620939379971940122249119813), (0,1558733898346011932837441525007798761213289224469288205191824470061986138842632601583931715463086686889896826396912557488162189567848059446173323748566027479332473356771944440052144526971441817615340873911125269888407933997973972035342727227307136863664673651193701080977283191849064286759836840212661752391508073606268183917115225788567862970219873518446014847570373729787367821846793122457044314775722961823321111320972297982782062299599115962138414388000720826100908073695713991163708488096766581055250354254796992472476814019495854998351088843193324893284752502558557021822874645590465974236118123412952273757987553626959445393865308543512724382664322769101128866512392235613410972190262480072688244403379457545182436712188374328980450000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow761, commonRow365, commonRow3, commonRow4, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow9, commonRow376, commonRow10, commonRow11, commonRow12, commonRow697, commonRow378, commonRow15, commonRow17, commonRow540, commonRow762, commonRow381, commonRow18, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow766, commonRow398, commonRow1357, commonRow44, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow63, commonRow64, commonRow922, commonRow66, commonRow68, commonRow69, commonRow770, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow638, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow552, commonRow639, commonRow416, commonRow80, commonRow640, commonRow773, commonRow418, commonRow554, commonRow419, commonRow774, commonRow555, commonRow83, commonRow422, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow96, commonRow98, commonRow776, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow429, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow111, commonRow115, commonRow558, commonRow117, commonRow119, commonRow777, commonRow1492, commonRow778, commonRow121, commonRow643, commonRow123, commonRow644, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow779, commonRow646, commonRow1297, commonRow565, commonRow708, commonRow144, commonRow451, commonRow150, commonRow152, commonRow712, commonRow975, commonRow154, commonRow155, commonRow713, commonRow156, commonRow783, commonRow158, commonRow160, commonRow786, commonRow654, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow176, commonRow573, commonRow180, commonRow182, commonRow183, commonRow1493, commonRow657, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow577, commonRow464, commonRow787, commonRow788, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow660, commonRow580, commonRow581, commonRow582, commonRow583, commonRow209, commonRow211, commonRow212, commonRow215, commonRow724, commonRow725, commonRow220, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1459, commonRow1494, commonRow1495, commonRow1496, commonRow1497, commonRow1498, commonRow1499, commonRow1500, commonRow1501, commonRow1502, commonRow1503, commonRow1470, commonRow1504, commonRow1505, commonRow1506, commonRow1507, commonRow1508, commonRow1509, commonRow1510, commonRow1478, commonRow1511, commonRow1512, commonRow1513, commonRow510, commonRow1514, commonRow1515, commonRow1516, commonRow1517, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1486, commonRow1487, commonRow1518, commonRow1488, commonRow1490, commonRow1519]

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

end MartonPFR.Certificate.Branch27.R5
