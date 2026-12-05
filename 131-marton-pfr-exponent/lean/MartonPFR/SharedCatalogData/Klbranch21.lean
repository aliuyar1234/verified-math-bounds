import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch21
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
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special55
import MartonPFR.ResolvedData.Special56

open Convexity

namespace MartonPFR.Certificate.Klbranch21.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,427,7,8,17,12,18,142,50,85,784,239,98,792,93,81,643,119,96,19,5,135,71,68,69,229,30,111,105,275,403,60,24,15,25,9,283,284,210,26,28,29,645,22,639,446,447,448,449,450,451,405,457,458,459,453,460,252,452,454,462,62,110,561,557,536,538,461,463,464,465,186,368,46,108,151,178,691,155,70,156,72,73,426,539,534,541,35,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,542,47,699,501,646,91,112,14,84,16,113,114,55,116,537,545,807,122,466,486,488,130,90,123,124,139,171,182,786,61,274,540,481,490,80,126,127,547,532,45,491,492,493,129,693,694,131,132,64,133,140,141,497,223,117,138,548,412,413,143,144,4,498,702,227,49,145,390,226,500,224,810,811,812,256,813,809,154,38,502,503,504,158,505,546,20,196,350,165,166,675,683,167,172,173,174,175,176,177,37,508,474,475,509,510,408,682,520,703,704,514,515,213,181,518,553,554,407,455,521,392,393,82,401,402,220,221,526,527,529,530,295,499,692,396,531,533,535,543,222,487,544,550,655,780,781,551,556,230,153,232,681,246,650,555,415,416,684,558,441,695,696,559,242,261,254,562,257,685,565,686,104,566,149,248,251,160,208,798,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1], [(2,-70834208866658626917140085973387066637213429427115064805437233815880676751362676510534994880599219760932212766676031437740325758752668355813161506896897264257813414948782951227487070207781023834939870596660837123754910297115133660380706407115145337549960679334955688805975396812573519416491783160535321850621222727459227097926749502980541444143092724749757287285092922456668875588911427576515024488659130308342231779442530307700214930399237995503533188506562706089150555422579840864083652989021023056431504347004111125384566663258150597782956757992319623113108201675158511499382206609519158560233068318533486983240455387611140384612035718890324671566544094955119551189021678623868730547053432236130304), (1,-17675610908651818076532275998467292944218935046618287234568000326932720080216044392151419674281150913337090279216171962550738555300667436310759425457873984886795620661393300428778026176836772095579662310731875970201787595022995425474935388871192069653789715423241558555549485838975730775183736658231157224947871321048116071333397314500609526922894110081093720243843383629960224889079596092731162963467508476032546537481116622643904038692287283462576161242422104279713249977500254433316737698320042432984401027934692236585943537060359282920213090265229313920450234680238427095226921498976755631670402481591758875609445576788148807620498059137671780961263519290379410655056964626881699855979735533273088), (0,7979137415227141661181770002854650438704362639111964635337598226881009631097271345157284157427334153712022283274439819950574371637348576977948141759464073608861215712178406550822579742186249532518137337761010656943460817803890645366627440489275706358838262663045230958603872458915961350811939280731951461248595038165399715184901091633735339530407637566065607434643208672906331153820402035625600913066776588137521785325047646651677442541462264764003922814766465221144815395660265894207696474259186991879034694551684437930031934143946405009205034455009717589675012447190300820269092955585250577259857480029266400255896959290742178134760682548594718764103478683149122822794153872007469116952279990511375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow632, specialRow351, specialRow3, specialRow352, specialRow526, specialRow527, specialRow4, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow943, specialRow23, specialRow26, specialRow364, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow892, specialRow42, specialRow1152, specialRow44, specialRow533, specialRow996, specialRow46, specialRow945, specialRow946, specialRow49, specialRow369, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow56, specialRow57, specialRow373, specialRow895, specialRow59, specialRow60, specialRow61, specialRow377, specialRow642, specialRow63, specialRow845, specialRow1312, specialRow1313, specialRow1314, specialRow67, specialRow1315, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow72, specialRow73, specialRow542, specialRow543, specialRow1154, specialRow950, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow75, specialRow387, specialRow77, specialRow79, specialRow388, specialRow848, specialRow547, specialRow81, specialRow82, specialRow951, specialRow716, specialRow773, specialRow548, specialRow774, specialRow87, specialRow90, specialRow91, specialRow394, specialRow395, specialRow549, specialRow94, specialRow95, specialRow775, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow98, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow117, specialRow648, specialRow120, specialRow401, specialRow720, specialRow554, specialRow402, specialRow557, specialRow781, specialRow127, specialRow850, specialRow404, specialRow406, specialRow408, specialRow1316, specialRow412, specialRow413, specialRow140, specialRow142, specialRow565, specialRow145, specialRow419, specialRow152, specialRow1317, specialRow570, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow1318, specialRow959, specialRow724, specialRow432, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow442, specialRow446, specialRow170, specialRow665, specialRow172, specialRow173, specialRow666, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow183, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow796, specialRow582, specialRow459, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1005, specialRow586, specialRow730, specialRow467, specialRow218, specialRow587, specialRow588, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1319, specialRow1320, specialRow1321, specialRow1322, specialRow1323, specialRow1324, specialRow1325, specialRow1326, specialRow1327, specialRow1328, specialRow1329, specialRow1330, specialRow1331, specialRow1332, specialRow1333, specialRow1334, specialRow1335, specialRow1336, specialRow1337, specialRow1338, specialRow1339, specialRow1340, specialRow1341, specialRow1342, specialRow298, specialRow1343, specialRow1344, specialRow1345, specialRow1346, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1347, specialRow1348, specialRow1349, specialRow1350]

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

end MartonPFR.Certificate.Klbranch21.R5
