import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch24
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
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special58
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special60

open Convexity

namespace MartonPFR.Certificate.Klbranch24.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,102,104,44,528,527,526,17,12,18,142,50,85,105,275,379,26,792,93,81,643,119,96,19,5,135,9,785,60,283,284,210,29,30,47,208,22,440,645,639,446,447,448,459,558,458,405,457,451,449,453,460,252,452,461,463,464,465,20,186,128,368,224,89,466,467,468,469,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,62,4,535,462,101,66,103,98,100,699,501,646,14,15,84,16,113,114,55,116,537,545,69,122,90,45,486,487,488,123,124,61,427,274,540,481,490,396,80,126,127,539,532,491,492,493,129,693,694,131,132,64,133,130,8,546,110,498,139,140,141,25,117,138,412,403,413,111,143,144,557,561,544,531,246,247,650,651,227,49,145,390,226,500,56,152,153,154,538,38,502,503,504,655,656,657,658,659,505,533,450,426,547,541,499,223,196,350,165,166,675,683,171,172,173,174,175,176,177,37,508,474,475,241,713,509,510,795,796,797,682,520,514,515,389,391,740,741,181,91,82,401,402,220,221,28,530,295,692,536,542,543,222,816,548,167,549,550,681,518,529,408,7,552,230,553,554,555,24,244,679,680,71,556,551,232,229,415,392,416,534,57,684,441,695,696,559,11,685,240,697,698,242,261,245,562,257,136,564,565,686,566,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,2,1,1,2,1,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,2], [(2,-344917030113160958096204406609408314087780671167504432159293143018619792440281227455294020456579709118149690715089351617634477669586256265533415298766549448833477214497716115311686244839725546029288452570409748074968031575974492152064724406867076468568650288746533182264479312073169589434518597964739482029803498234894309377695634541659936846122989870778655231219035840503606977120885450410416102711913250277837972285024958053463819272954170943561699964288303409281903357378368483466864707652507772408250441437726283677146781302023321571357600616063629482071358473819413122474876535004639906913107137184826862871240657336086022812445430252523790869765673753580571126479509602718697562606090), (1,-106572115892017624529601076065263377069429708446884118356837970363248114384815410464867482498924360545574743835407224400004573447069955986075658167671487547529587917426632805302639966089192108513075474609592049565057778429368944470816077501399482121502841103340867707393619190354440610727226347206564238136662335158582669180486843369480178962558987257337085673992643048495349575380492756933105880933494711107468749639220795537131611546561538157919288262970934936476005949082784747595121882083478703164595321400913742312237121824184994257156180861934516544752182286053136449284719210565524487073359159390869495716503134185945525648683615583607444268071281053313917812250242947815166648088053), (0,42749906442584581995347364760199265733868180127843948973584693753424176730776799300701307565347335967604753869003808954938709738868054190112049728829112897974385700670500913854103023273932796028659252305688630495850719311167889065938591974706277573481426639334511143313493364512573300978550375624552256291090724166332784090897573470308762476276823806302778199533850966006688283546229187050201931978419886289527899788764977606525019543001715672466662665026984721621271340249822471050299546671417678675564330705343541669824929096688906982413113552836928723942592040476396772024282267353903524476583060339214624426947206262121448419789368748732556217485645745875257449326414503899571366706875)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow835, specialRow351, specialRow3, specialRow708, specialRow526, specialRow527, specialRow4, specialRow354, specialRow7, specialRow355, specialRow1417, specialRow356, specialRow357, specialRow13, specialRow942, specialRow16, specialRow17, specialRow18, specialRow19, specialRow359, specialRow23, specialRow638, specialRow27, specialRow28, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow890, specialRow367, specialRow891, specialRow42, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow48, specialRow49, specialRow841, specialRow370, specialRow51, specialRow371, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow842, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow1418, specialRow376, specialRow642, specialRow63, specialRow1419, specialRow67, specialRow379, specialRow380, specialRow68, specialRow381, specialRow69, specialRow383, specialRow846, specialRow897, specialRow541, specialRow72, specialRow73, specialRow542, specialRow384, specialRow74, specialRow712, specialRow643, specialRow386, specialRow713, specialRow544, specialRow545, specialRow387, specialRow1420, specialRow77, specialRow79, specialRow388, specialRow82, specialRow951, specialRow389, specialRow716, specialRow548, specialRow392, specialRow89, specialRow92, specialRow394, specialRow549, specialRow94, specialRow95, specialRow97, specialRow552, specialRow776, specialRow553, specialRow104, specialRow105, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow1422, specialRow120, specialRow401, specialRow720, specialRow555, specialRow1044, specialRow1423, specialRow558, specialRow722, specialRow131, specialRow650, specialRow407, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow1424, specialRow561, specialRow414, specialRow562, specialRow139, specialRow140, specialRow142, specialRow565, specialRow1003, specialRow145, specialRow147, specialRow418, specialRow568, specialRow788, specialRow150, specialRow420, specialRow1278, specialRow154, specialRow423, specialRow156, specialRow157, specialRow424, specialRow790, specialRow426, specialRow1425, specialRow429, specialRow430, specialRow959, specialRow724, specialRow432, specialRow574, specialRow163, specialRow165, specialRow1426, specialRow437, specialRow577, specialRow578, specialRow442, specialRow445, specialRow446, specialRow169, specialRow794, specialRow1427, specialRow665, specialRow171, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow580, specialRow175, specialRow177, specialRow180, specialRow181, specialRow581, specialRow182, specialRow1048, specialRow186, specialRow187, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow194, specialRow582, specialRow728, specialRow729, specialRow797, specialRow463, specialRow196, specialRow197, specialRow465, specialRow199, specialRow1005, specialRow855, specialRow467, specialRow588, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow273, specialRow800, specialRow593, specialRow1428, specialRow1429, specialRow1430, specialRow1431, specialRow1432, specialRow1433, specialRow1434, specialRow1435, specialRow1436, specialRow1437, specialRow1438, specialRow1439, specialRow1440, specialRow1441, specialRow1442, specialRow1443, specialRow1444, specialRow1445, specialRow1446, specialRow1447, specialRow1448, specialRow1449, specialRow1450, specialRow298, specialRow1451, specialRow1452, specialRow1453, specialRow1454, specialRow304, specialRow305, specialRow306, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1413, specialRow1455, specialRow1456, specialRow1457, specialRow1458]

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

end MartonPFR.Certificate.Klbranch24.R5
