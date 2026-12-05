import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch28
import MartonPFR.CommonCatalogData.Library
import MartonPFR.SharedCatalogData.Library
import MartonPFR.ResolvedData.Special0
import MartonPFR.ResolvedData.Special1
import MartonPFR.ResolvedData.Special2
import MartonPFR.ResolvedData.Special3
import MartonPFR.ResolvedData.Special4
import MartonPFR.ResolvedData.Special5
import MartonPFR.ResolvedData.Special6
import MartonPFR.ResolvedData.Special7
import MartonPFR.ResolvedData.Special8
import MartonPFR.ResolvedData.Special9
import MartonPFR.ResolvedData.Special10
import MartonPFR.ResolvedData.Special11
import MartonPFR.ResolvedData.Special12
import MartonPFR.ResolvedData.Special13
import MartonPFR.ResolvedData.Special14
import MartonPFR.ResolvedData.Special15
import MartonPFR.ResolvedData.Special16
import MartonPFR.ResolvedData.Special17
import MartonPFR.ResolvedData.Special18
import MartonPFR.ResolvedData.Special19
import MartonPFR.ResolvedData.Special21
import MartonPFR.ResolvedData.Special22
import MartonPFR.ResolvedData.Special23
import MartonPFR.ResolvedData.Special24
import MartonPFR.ResolvedData.Special25
import MartonPFR.ResolvedData.Special26
import MartonPFR.ResolvedData.Special27
import MartonPFR.ResolvedData.Special29
import MartonPFR.ResolvedData.Special30
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special64
import MartonPFR.ResolvedData.Special65

open Convexity

namespace MartonPFR.Certificate.Klbranch28.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,84,14,165,66,44,142,50,85,792,93,81,19,5,135,71,68,69,9,26,785,60,105,275,403,283,284,210,29,18,30,47,208,22,440,645,639,446,447,448,449,450,451,452,453,426,454,405,457,458,459,460,252,239,462,62,110,537,536,490,461,463,464,465,294,130,295,223,186,368,224,46,108,151,178,691,160,155,70,156,72,12,73,539,534,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,103,274,481,793,794,699,501,646,15,16,113,114,55,116,122,90,123,124,139,171,182,786,396,80,126,127,45,491,492,493,129,693,466,694,487,140,141,25,117,138,412,413,111,143,144,246,247,650,651,4,498,752,227,49,145,390,226,500,154,38,502,503,486,504,158,505,427,8,61,546,540,547,541,20,196,350,533,535,166,675,683,225,222,173,37,508,474,475,241,713,509,510,682,520,526,527,190,514,515,519,681,389,391,455,521,7,392,393,401,402,220,221,28,529,530,499,692,531,532,488,538,542,543,544,545,548,167,550,655,56,152,82,551,552,98,702,553,554,555,24,17,91,556,119,230,153,232,229,518,408,172,415,416,684,558,557,441,695,696,559,242,261,11,245,562,257,685,565,686,104,566,149,248,561,251,798,571,570,578,579,445,593,594,757,758,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2], [(2,-3581122644377218365879573869105833797067136020053203283678705812053757032587063767885414715240180428473675102966226773159527235940162907857368685516211441861225890444148607173920878007585968838274664813772707192888990947387569572252572898395361923776518069556753870714183439649155210620987911900488222099073196531624722980500799086992807832587887915182031974982035075957481378546205795648081336310171402268470641226307035909748161902311817907895665012874229046680025671723140876170307055982618660143603410402787467625433438224237344896792289934080299131314575175848362239734249360210433289529067575595576329771720251740734250310521701520865882203483025936603232340614904105650343632836128343677604811644666571066988), (1,-1304607850284413117564761122921082131734660717759016573119628026741017555640401809827591496738700194878768291752564346291958435278930153853503044095735539037622998941403924552317328659714123167889426564448604824638918345611484630775497458069151595577014150411182188163701106759036225749435383596416392157730138683633314336085552073970195139698536440959100899564416799415713568598450684144555756340786178309288957498962251514191149395532869882331816897724620042644439585177443897268107113316631021562423120226217004129703107828470666265731969116968215406514296518515041583492208928407442679597134734213227778348601648197378101615484962778919904788344761118037729688604147981443274120169874676690155408899996226288099), (0,474148320883045450784103665248696454311962271733816630101538866573338036698153803563040114241688963812955295781430664510452357279674353124211539850768873872842497500798708281934814446308051153893080801550101472990359620949494595608160848702003291902171923368813722907574060645263563773742172186963658150848367200871024352964908102507052106595424263328176343346799768870376289395885812028039337719748547754383048345413721775908535956639776392524724708879072901510161276104713671187917689495354961016212385898014677669766810954453631686838927467896688955783965105885873931776526974098669830100747113890280878290368211954282283483753337215685752822307678170225586694010574706673017988333788682414411092541055516597125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow765, specialRow3, specialRow526, specialRow4, specialRow5, specialRow354, specialRow6, specialRow7, specialRow355, specialRow1417, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow22, specialRow1489, specialRow944, specialRow23, specialRow24, specialRow362, specialRow26, specialRow27, specialRow364, specialRow837, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow532, specialRow42, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow369, specialRow370, specialRow371, specialRow52, specialRow641, specialRow535, specialRow771, specialRow56, specialRow373, specialRow59, specialRow60, specialRow376, specialRow61, specialRow772, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow711, specialRow1351, specialRow643, specialRow386, specialRow713, specialRow714, specialRow544, specialRow77, specialRow79, specialRow546, specialRow388, specialRow715, specialRow81, specialRow82, specialRow951, specialRow548, specialRow391, specialRow85, specialRow392, specialRow90, specialRow849, specialRow91, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow553, specialRow99, specialRow100, specialRow101, specialRow105, specialRow397, specialRow106, specialRow107, specialRow110, specialRow111, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow119, specialRow648, specialRow120, specialRow399, specialRow401, specialRow1495, specialRow1496, specialRow649, specialRow407, specialRow408, specialRow560, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow412, specialRow783, specialRow1000, specialRow414, specialRow563, specialRow142, specialRow565, specialRow902, specialRow418, specialRow786, specialRow419, specialRow152, specialRow1535, specialRow420, specialRow154, specialRow423, specialRow156, specialRow157, specialRow424, specialRow571, specialRow426, specialRow791, specialRow1318, specialRow959, specialRow431, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow440, specialRow577, specialRow578, specialRow167, specialRow442, specialRow446, specialRow170, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow906, specialRow580, specialRow180, specialRow181, specialRow581, specialRow726, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow960, specialRow194, specialRow582, specialRow728, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow196, specialRow197, specialRow585, specialRow199, specialRow586, specialRow467, specialRow587, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1462, specialRow1463, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1500, specialRow1537, specialRow1538, specialRow1563, specialRow1540, specialRow1541, specialRow1542, specialRow1543, specialRow1544, specialRow1545, specialRow1546, specialRow1511, specialRow1547, specialRow1548, specialRow1549, specialRow1550, specialRow1551, specialRow1552, specialRow1553, specialRow1519, specialRow1564, specialRow1554, specialRow1555, specialRow1556, specialRow298, specialRow1557, specialRow1558, specialRow1559, specialRow1560, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow515, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1565, specialRow1561, specialRow1566, specialRow1567, specialRow1562]

theorem innerChecked : inner.sharedCheck rows columns.size (resolvedTerms signedData) := by
  apply inner.checkedResolved
  decide +kernel

theorem innerAssembled {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (val : OrdinaryValues (homogeneous w F) τ meanings x) (shared : SharedValues w F τ sharedMeanings x)
    (cl : ClusterValues w F τ sharedMeanings x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ specialContext.diagonal.value specialContext.general.value specialContext.points) : sparseValue inner.target x≤0 :=
  inner.withResolved rowsChecked rowsSize nonpositive signedData innerChecked w F sym τ ha val shared cl obj h

end MartonPFR.Certificate.Klbranch28.R5
