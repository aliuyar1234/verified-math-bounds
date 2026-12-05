import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch27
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
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special64
import MartonPFR.ResolvedData.Special65

open Convexity

namespace MartonPFR.Certificate.Klbranch27.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,47,817,10,9,102,104,44,528,527,526,84,14,165,66,17,12,18,22,19,190,142,50,85,792,93,81,5,135,71,68,69,105,275,403,60,24,15,25,283,284,210,26,28,8,29,30,440,645,639,446,447,448,452,453,426,454,405,457,451,449,458,459,460,252,239,462,62,110,537,536,490,461,463,464,465,294,130,295,223,20,186,128,368,224,46,108,151,178,691,155,70,156,72,73,539,534,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,103,274,481,793,794,699,501,646,16,113,114,55,116,122,90,123,124,139,171,182,786,396,80,126,127,45,491,492,493,455,692,129,693,466,694,131,132,64,133,140,141,117,138,412,413,111,143,144,246,247,650,651,4,498,487,499,227,49,145,390,226,500,154,38,502,503,486,504,158,505,427,61,546,540,450,547,541,196,350,533,535,166,675,683,172,173,37,508,474,475,241,713,509,510,795,796,797,386,387,682,520,514,515,521,392,393,818,401,402,220,221,529,530,531,532,488,538,542,543,222,544,545,548,167,550,655,758,728,681,523,525,518,7,56,152,82,98,702,553,554,555,244,679,680,91,147,556,551,119,230,208,153,814,819,820,181,232,229,408,415,416,684,57,558,557,441,11,695,696,559,242,261,245,562,257,685,565,686,566,248,561,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,1,2,2], [(2,-26423706411813296273062693472894549641534099161281937409202525369004827259426810545067837394090698897826961469336323768217117640310139886672108793430088617258367459945258038669209495182179629189402321897178133005089837179927375420406817436151228138001890163624058974910913365540745302095013013106881360493895321901841984093108521144318416930489700108413160983864388705316011118567832953410932013030149916457247010500174396357812656092992949327121442285146240308022723453401059689425863816728779501943534557859526961397166517553800111688693275097979691441608257684189438428150871327101896603184452953947245589001038308502100335047901438561365662034938991405171013236941500415054347605208630923319934412755217650322), (1,-9536697590914589795078845015580144569859570795984277641191530054288961081458491277921324483704160630625705613859979745639270758298919490340286454549571257111736173373935047863620070399873360682256286519626490124293153474136342926429720743548172710126300708453597288615074822605732029170819914855751635053383483117144920651237401783807099957847575416045447244932185967773939673730389879566147508018831381906144930478771806045437527905290601253644208071026961001560516634835894703374779294242029596725684738517060658001961349209891122814634546890420234546865860398179792331007617264840126294332990498590826374975123328037718641950774728956351465537874988335741419514835009013519852442327303054864192332944730431950), (0,3486140797349773132223627799350246094569988034206765285830770335016172465307532177504855335177134107027389103779695176046787378533975212526229417085458565395788714419312112356671970875658934955106254964857588203225338581911915509934406981811543326057877085939249459984703010201723942753996094906641980628858134281226131165134725068045781317720212351568246484215663654320217504211914072144973069413667245145371028225991092702468315716637982857847617582131569306224521857216505104099738530125990755152962774454837875316452375098631541096389794277012621291275162874046312585813242400921735673986463749170548570096943104402095664782261109238873713269526362596640295681398767888085499614790356590630849898353664663125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow1488, specialRow835, specialRow765, specialRow351, specialRow633, specialRow3, specialRow526, specialRow4, specialRow5, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow22, specialRow1489, specialRow944, specialRow23, specialRow24, specialRow362, specialRow638, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow532, specialRow42, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow369, specialRow370, specialRow371, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow53, specialRow54, specialRow56, specialRow1533, specialRow373, specialRow59, specialRow60, specialRow376, specialRow61, specialRow538, specialRow642, specialRow63, specialRow67, specialRow380, specialRow539, specialRow68, specialRow540, specialRow69, specialRow846, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow74, specialRow643, specialRow386, specialRow713, specialRow544, specialRow545, specialRow387, specialRow77, specialRow78, specialRow79, specialRow546, specialRow388, specialRow81, specialRow82, specialRow951, specialRow548, specialRow391, specialRow90, specialRow91, specialRow1493, specialRow395, specialRow94, specialRow95, specialRow96, specialRow97, specialRow99, specialRow100, specialRow101, specialRow105, specialRow397, specialRow106, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow119, specialRow648, specialRow120, specialRow121, specialRow401, specialRow1494, specialRow122, specialRow123, specialRow557, specialRow722, specialRow1495, specialRow1496, specialRow130, specialRow408, specialRow560, specialRow410, specialRow1379, specialRow133, specialRow412, specialRow561, specialRow1000, specialRow1534, specialRow140, specialRow142, specialRow565, specialRow902, specialRow418, specialRow568, specialRow419, specialRow655, specialRow1497, specialRow152, specialRow1535, specialRow420, specialRow1498, specialRow1499, specialRow154, specialRow423, specialRow156, specialRow658, specialRow424, specialRow571, specialRow791, specialRow1536, specialRow427, specialRow1318, specialRow959, specialRow431, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow438, specialRow440, specialRow904, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow445, specialRow446, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow580, specialRow180, specialRow452, specialRow181, specialRow581, specialRow453, specialRow726, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow194, specialRow582, specialRow583, specialRow195, specialRow463, specialRow196, specialRow197, specialRow585, specialRow199, specialRow1005, specialRow467, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow242, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1500, specialRow1537, specialRow1538, specialRow1539, specialRow1540, specialRow1541, specialRow1542, specialRow1543, specialRow1544, specialRow1545, specialRow1546, specialRow1511, specialRow1547, specialRow1548, specialRow1549, specialRow1550, specialRow1551, specialRow1552, specialRow1553, specialRow1519, specialRow1554, specialRow1555, specialRow1556, specialRow298, specialRow1557, specialRow1558, specialRow1559, specialRow1560, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow515, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1527, specialRow1528, specialRow1561, specialRow1529, specialRow1531, specialRow1562]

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

end MartonPFR.Certificate.Klbranch27.R5
