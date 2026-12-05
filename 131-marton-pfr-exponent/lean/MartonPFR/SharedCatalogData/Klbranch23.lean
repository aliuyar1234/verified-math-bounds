import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch23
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
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special58
import MartonPFR.ResolvedData.Special59

open Convexity

namespace MartonPFR.Certificate.Klbranch23.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,142,50,85,3,792,93,81,643,119,96,5,105,275,403,60,19,9,283,284,210,26,27,28,8,29,18,30,22,440,645,639,446,447,448,449,450,451,452,453,426,405,457,460,252,458,454,239,462,62,110,537,490,461,463,464,465,294,130,295,20,186,128,368,561,531,135,46,108,151,178,691,155,68,70,156,72,12,73,539,534,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,98,100,542,548,47,699,501,646,14,15,84,16,113,114,55,116,545,69,122,90,123,124,139,171,182,786,274,489,406,61,427,540,481,396,80,126,127,532,45,491,492,493,693,466,694,487,4,546,498,140,141,25,117,138,412,413,111,143,144,129,158,499,227,49,145,390,226,500,224,154,557,558,544,538,38,502,503,486,504,655,656,657,658,659,505,547,541,223,196,350,165,166,675,683,225,222,172,173,37,508,474,475,509,510,682,514,515,721,722,6,518,520,389,391,392,393,401,402,220,221,529,530,692,533,535,536,488,543,167,550,681,523,525,408,7,551,230,456,511,815,71,553,554,555,24,17,556,208,153,229,232,91,82,415,416,684,459,441,695,696,559,242,261,11,245,562,257,685,565,686,566,149,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,2], [(2,-26310001459262088378870126271939680081077711083122443234466086336158464474039603906909821852904051299151660664059709406416297683399836741512931964336753798020880683347206887884602881515207642059926730721206145608471690922671592754540228489430176594264406124916730950694380529524387117329561600391848764540139151147754217914289174760008639823358214771613553984220214733440552266503808660093015061995782597998671428750175940646958555187471309175801520449568092638276294423296863164041023198934036596904134154517748962609292975671217000054535933388054130982087075297997750529989435450963402334374213160339734932836062747466936736395585115044483649014418304498161581324431020869126897281086112987442973536792), (1,-7661486827020085385474441879214489078947128151710341061125606013116264688858249695010011453374190037120047124265840725515925728267066943172364264819339086774846665416364076647679767211071985049043070584745444887751347225140732094498842251454459387966516579090447839908760491117577212416309445174914926197990185443933603105670047580428262539352875908893972271180144971321624548929047510149560165070827486159631601063930345034288814419981792978420443489992300616192882433954824344272135147715520376737775720408539529023860392610950450114460635283152286554550869845315915503614413670123988320023465016346741847038907094001783382809808015603413467455220077219903167690200818146531843511348894357555718581444), (0,3177358087713891145160586249177021719212939832843157738327770598479339512330654865988299698789051262734501899576870279784587157356233954257115356104483137104799511120301820534043619829462011514895299637434812325278051174179205031877353387665956207025756387089317277249237912453917271502762315519511844765153961510325566104857110446208012993179513401142770289981023127278171413583020405668075487497689099199082791662046530758789851613656918379634478777824173505333001585867453214962126679281069300416181617492568219375463544775737983442663186498855400310492343025051853662585973694394010848423555415146955913836164454022596339694230105422008549038129870873009678380950736566408459221087732201617139144375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow835, specialRow3, specialRow526, specialRow527, specialRow6, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow944, specialRow23, specialRow24, specialRow638, specialRow1375, specialRow364, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow892, specialRow368, specialRow42, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow49, specialRow369, specialRow50, specialRow841, specialRow370, specialRow371, specialRow998, specialRow52, specialRow535, specialRow771, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow896, specialRow1153, specialRow538, specialRow642, specialRow947, specialRow63, specialRow65, specialRow845, specialRow67, specialRow379, specialRow380, specialRow68, specialRow381, specialRow69, specialRow846, specialRow897, specialRow541, specialRow72, specialRow73, specialRow542, specialRow711, specialRow74, specialRow643, specialRow386, specialRow714, specialRow544, specialRow387, specialRow77, specialRow79, specialRow547, specialRow81, specialRow82, specialRow951, specialRow389, specialRow1376, specialRow548, specialRow774, specialRow392, specialRow91, specialRow94, specialRow95, specialRow96, specialRow97, specialRow553, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow111, specialRow114, specialRow117, specialRow118, specialRow648, specialRow120, specialRow401, specialRow555, specialRow123, specialRow1377, specialRow953, specialRow781, specialRow405, specialRow649, specialRow650, specialRow1378, specialRow408, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow412, specialRow783, specialRow414, specialRow562, specialRow1381, specialRow142, specialRow565, specialRow145, specialRow1382, specialRow1383, specialRow1157, specialRow655, specialRow420, specialRow1278, specialRow154, specialRow155, specialRow156, specialRow1384, specialRow789, specialRow790, specialRow425, specialRow427, specialRow429, specialRow959, specialRow574, specialRow163, specialRow164, specialRow434, specialRow165, specialRow166, specialRow437, specialRow576, specialRow577, specialRow578, specialRow442, specialRow443, specialRow446, specialRow169, specialRow170, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow183, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow582, specialRow459, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow465, specialRow1005, specialRow588, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1385, specialRow1386, specialRow1387, specialRow1388, specialRow1389, specialRow1390, specialRow1391, specialRow1392, specialRow1393, specialRow1394, specialRow1395, specialRow1396, specialRow1397, specialRow1398, specialRow1399, specialRow1400, specialRow1401, specialRow1402, specialRow1403, specialRow1404, specialRow1405, specialRow1406, specialRow1407, specialRow298, specialRow1408, specialRow1409, specialRow1410, specialRow1411, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1412, specialRow1413, specialRow1414, specialRow1415, specialRow1416]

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

end MartonPFR.Certificate.Klbranch23.R5
