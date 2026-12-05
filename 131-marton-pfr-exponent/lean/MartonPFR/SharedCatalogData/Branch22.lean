import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch22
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
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common55
import MartonPFR.ResolvedData.Common56

open Convexity

namespace MartonPFR.Certificate.Branch22.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,4,5,6,98,119,643,142,50,85,105,275,379,3,96,19,135,229,30,111,403,60,9,283,284,210,27,28,29,18,182,139,171,645,22,639,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,462,62,110,274,61,536,533,561,557,538,461,463,464,465,130,223,20,186,128,368,224,455,692,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,498,481,699,38,646,502,47,501,14,15,84,16,113,57,55,114,59,116,239,719,720,537,545,530,69,122,466,486,488,490,81,80,93,126,127,539,532,45,491,492,493,693,694,497,160,140,141,25,117,138,547,542,548,412,413,143,144,406,129,158,90,487,499,227,49,145,390,226,500,154,91,157,503,504,124,505,427,546,540,534,541,196,350,675,683,172,166,167,173,37,508,474,475,509,510,408,703,704,514,515,705,706,707,213,181,516,517,660,661,553,554,521,392,393,82,723,724,725,220,221,526,527,529,295,396,531,535,543,222,544,550,655,518,551,193,194,195,556,401,402,24,165,230,17,244,679,680,147,681,71,153,232,246,650,555,415,416,454,684,558,441,695,696,242,261,559,11,245,562,257,685,565,686,104,566,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-21573987279704422465882107418210787227744670775652996653424425778417215199965077535352485608243713234122252465867584271789020870954312899891022374728943659831471016922536064258375868807671762792253542056126179205718132847230113472041497023943150088669997719911226095781148095353527969216938252452441422257691882151684415680271507630296216056887672075870380329667135853340283827805245905387135378067893922863914443318267202714096981649381521349526955598698949913523911381402538777777808469446478049821074656932385952257592051424453437640851641855032977896393216953727323514801921300800807001790796845349210104823900063606438860531612046993081895552200385885807299512841834857026058164130280761503877773001762229415186477698209511027358543118976538891651346038), (1,-5473738856810408682595053913345184771242066800882855280180968626837322518574820107046793689151923797437008456002561314827921056270349566757402300754516699122735424603395082684494561577782428677471424603122031233909684344678924787595120194311198211777699186776558258228388543628777525694477211108754546070948836515904402983296076095410421317222320257989760665054356951619268275626438280889648701186157990292504702817650709075232370923800007446825755610238322247998107903879599088449600214547950406096565451025669608126529547541557849563820918800651956018407563603255689962158630896223815154960212975071105851665954343039631422140140415044405088604742537337981876438344921727698602874860413047098780903435860138599320558916197220719168847394150841282370467223), (0,2439066643155047941458555054095166142279637755930304448110795034412128503689291968361757831725221850143471006878545556598817786481460661913156055592707012155160030962917567217977119845028597721359232624449272949518113525983597235111100713100695796970957318309284850938733309853160179094187450442552304717460839676742208346995248163900581202413072867064485220294259661510717535199133242635972196004341327821087262296151557974280817638191651243186313858630576045266683423723589544471997539556534023937695398754941271780054521758637555107017810948809234908522598850746943924568417646274982088617177602062838780236520364911837731527265917612399261663931471904757003839360250166529438293894236952225931617392800952171918827457553347913507153223372049292159723750)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow1256, commonRow2, commonRow3, commonRow1126, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow9, commonRow10, commonRow11, commonRow377, commonRow378, commonRow14, commonRow379, commonRow15, commonRow381, commonRow18, commonRow1047, commonRow827, commonRow19, commonRow968, commonRow21, commonRow384, commonRow828, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow34, commonRow35, commonRow37, commonRow543, commonRow764, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow40, commonRow398, commonRow44, commonRow919, commonRow45, commonRow545, commonRow637, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow54, commonRow832, commonRow547, commonRow548, commonRow58, commonRow769, commonRow921, commonRow60, commonRow62, commonRow549, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow1133, commonRow73, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow77, commonRow639, commonRow416, commonRow80, commonRow640, commonRow553, commonRow418, commonRow554, commonRow555, commonRow83, commonRow84, commonRow86, commonRow556, commonRow423, commonRow89, commonRow641, commonRow775, commonRow93, commonRow557, commonRow96, commonRow926, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow642, commonRow110, commonRow111, commonRow113, commonRow115, commonRow117, commonRow119, commonRow121, commonRow122, commonRow643, commonRow123, commonRow126, commonRow972, commonRow644, commonRow1296, commonRow1136, commonRow443, commonRow1260, commonRow779, commonRow706, commonRow132, commonRow136, commonRow138, commonRow139, commonRow140, commonRow141, commonRow708, commonRow929, commonRow451, commonRow151, commonRow1331, commonRow152, commonRow712, commonRow154, commonRow155, commonRow158, commonRow785, commonRow652, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow656, commonRow183, commonRow575, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow577, commonRow199, commonRow464, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow582, commonRow583, commonRow209, commonRow791, commonRow211, commonRow212, commonRow215, commonRow220, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1300, commonRow1332, commonRow1333, commonRow1334, commonRow1335, commonRow1336, commonRow1306, commonRow1337, commonRow1338, commonRow1339, commonRow1340, commonRow1311, commonRow1341, commonRow1342, commonRow1314, commonRow1343, commonRow1344, commonRow1345, commonRow1346, commonRow1319, commonRow1347, commonRow1348, commonRow1349, commonRow510, commonRow1350, commonRow1351, commonRow1352, commonRow1353, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1354, commonRow1355, commonRow1328, commonRow1329, commonRow1330, commonRow1356]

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

end MartonPFR.Certificate.Branch22.R5
