import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch20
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
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special54

open Convexity

namespace MartonPFR.Certificate.Klbranch20.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,427,7,8,98,119,643,17,12,18,142,50,85,96,19,5,135,229,30,111,24,15,25,9,283,284,210,26,275,27,28,29,22,44,440,645,105,639,446,447,448,449,450,451,459,558,458,405,457,460,252,426,453,452,454,239,3,462,62,110,561,557,536,538,799,97,800,461,463,464,465,186,368,224,46,108,151,178,691,155,68,70,156,72,73,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,100,542,47,699,501,646,91,112,14,84,16,113,57,55,114,59,116,537,545,69,122,90,123,124,61,60,274,540,481,490,81,80,93,126,127,547,532,45,491,492,493,129,693,466,694,487,130,139,140,141,117,138,548,412,403,413,143,144,4,498,499,227,49,145,390,226,500,154,38,502,503,486,504,158,505,546,223,20,196,350,675,683,171,172,166,173,37,508,474,475,509,510,682,703,704,526,527,190,514,515,518,520,778,779,665,666,667,455,521,392,393,82,401,402,220,221,519,529,530,295,692,396,531,533,535,488,543,222,544,167,550,655,728,681,408,230,516,517,553,554,555,379,551,71,556,153,232,415,416,684,441,695,696,559,242,261,254,562,257,685,565,686,104,566,256,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1], [(2,-20064883919329374597007630052957241364239695595712505664498033407031498182059364252358480246222568021549129519825694395836577009671844412732374105444495275014291617996641712247194491057485920124303933329002129944399695931479148012878885200095524590170444825381661844758674897685598972859562572091658534535014013914943463466276192337910632125541195693420663837260054206502509736864473992207445745481660161397235071526677006870664997045163473927946211796982510095419203678120778154937548529486520331656072706917177043558896786924264237294563625896628376257780829568313823190779925872892462281501691590699467243587226635509933643046316682018358025786577993461859830525983135422815906731195587728292682), (1,-4751706691757381140947240644535196751189206541612091372618603552458658946714044867893105618943995185952724952850206912826736444441085479623871783836013105093519805634466759698363346327672460416324967539220263277388405198700316925146661786253877853931134130213930249815358068273660337067369332109893089694728086000121869619115361830418515603096215345289653362900804043391477053403537472384304846237784680298118609541386886682357327664398297187523686683351890851387376912777735224993608467294177731471285584900860127866087105331867859116401582542409213403387938502391799987471285709281150582711634110947038130626957932612785316023605296865385133276872638894467076478359964624664708703802381411473660), (0,2204167413973272789876050995671574261770223971318097433878230410396254445720582701124467204034335381804848599454863694443508822072655797376776097139066210232488948006444885211726796104620715379781649040146168150107895414076265895912314116849385427817901251717042490202398455797255453826932642727531198262683345247514020325644289438135411178270565773548003408657431003682486988795250688046733221577014548315702586892610440399957289501841553021731490749417670855939565214100856819495605811460522182005130054468262419364873863781839839682690139419678605758818473221341254300418648753112425119813112891330335696414575116068642176409790913688084526618769321658249184518583818181253774150215084171762250)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow632, specialRow1236, specialRow351, specialRow3, specialRow527, specialRow4, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow358, specialRow942, specialRow16, specialRow17, specialRow19, specialRow20, specialRow359, specialRow637, specialRow1238, specialRow21, specialRow22, specialRow943, specialRow709, specialRow23, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow892, specialRow42, specialRow1152, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow771, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow61, specialRow538, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow541, specialRow72, specialRow542, specialRow384, specialRow74, specialRow643, specialRow386, specialRow544, specialRow387, specialRow644, specialRow77, specialRow79, specialRow848, specialRow715, specialRow547, specialRow81, specialRow82, specialRow717, specialRow548, specialRow391, specialRow774, specialRow86, specialRow1116, specialRow90, specialRow91, specialRow394, specialRow395, specialRow549, specialRow94, specialRow95, specialRow646, specialRow1080, specialRow96, specialRow97, specialRow552, specialRow553, specialRow98, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow648, specialRow120, specialRow401, specialRow554, specialRow122, specialRow402, specialRow557, specialRow558, specialRow850, specialRow650, specialRow406, specialRow1199, specialRow1200, specialRow132, specialRow410, specialRow413, specialRow1277, specialRow1118, specialRow142, specialRow565, specialRow147, specialRow152, specialRow570, specialRow420, specialRow1278, specialRow423, specialRow156, specialRow571, specialRow430, specialRow959, specialRow574, specialRow163, specialRow164, specialRow166, specialRow437, specialRow438, specialRow575, specialRow577, specialRow578, specialRow442, specialRow446, specialRow169, specialRow665, specialRow172, specialRow173, specialRow906, specialRow666, specialRow174, specialRow725, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow187, specialRow727, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow583, specialRow195, specialRow463, specialRow196, specialRow1005, specialRow1203, specialRow730, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow242, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1280, specialRow1281, specialRow1282, specialRow1283, specialRow1284, specialRow1285, specialRow1286, specialRow1287, specialRow1288, specialRow1289, specialRow1290, specialRow1291, specialRow1292, specialRow1293, specialRow1294, specialRow1295, specialRow1296, specialRow1297, specialRow1298, specialRow1299, specialRow1300, specialRow1301, specialRow1302, specialRow298, specialRow1303, specialRow1304, specialRow1305, specialRow1306, specialRow1307, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1308, specialRow1309, specialRow1310, specialRow1311]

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

end MartonPFR.Certificate.Klbranch20.R5
