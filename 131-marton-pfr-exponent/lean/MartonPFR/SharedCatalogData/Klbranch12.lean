import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch12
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

open Convexity

namespace MartonPFR.Certificate.Klbranch12.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,17,12,18,22,19,190,142,50,85,784,239,98,105,275,379,3,26,792,93,81,5,135,229,30,111,24,15,25,9,283,284,210,27,28,8,29,645,639,443,444,445,446,447,448,452,453,426,454,459,558,458,405,457,451,449,460,252,450,462,561,557,536,538,537,490,461,463,464,465,294,130,295,223,455,160,692,20,186,128,368,46,108,151,178,691,155,68,70,156,72,73,539,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,534,542,699,37,646,508,47,501,62,4,535,110,14,84,16,113,114,55,116,807,122,466,486,488,90,45,487,123,124,61,427,60,274,540,481,80,126,127,491,492,493,693,694,546,498,69,139,140,141,117,138,547,548,412,403,413,143,144,787,499,702,227,49,158,129,145,390,226,500,224,154,503,504,474,674,505,533,171,172,196,350,165,166,675,683,225,222,173,475,509,510,795,796,797,386,387,514,515,662,663,664,519,681,518,520,553,554,407,389,391,521,7,392,393,91,220,221,529,530,396,531,532,543,544,545,167,550,655,523,525,408,780,781,119,96,230,100,401,402,147,720,551,208,153,232,82,38,556,555,415,416,684,441,11,695,696,240,559,242,261,245,562,257,685,565,686,566,248,149,251,687,572,573,574,575,568,782,632,631,583,584,585,586,587,588,571,570,578,579,593,594,595,596,597,598,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1], [(2,-245124223391305307401334308132115234539846587978134330963175054631604436902295263867831250730909773014155443563182561692224758689266772784057979250771411626491012632923797801056410799116652532177868489959497239072448811613774870575971260010377414992940806357542535928830475527219146961563767381770892022879697532381716238333789182330220459985758338563772688965635266596307662264741440458784631180030232348722480998497850876272853066135399756197818915483096050790795820014868843621075357757472459491275842164071382822336337142449180804263155062514701770733253971671579981893002347778081056243622568763762898457134806239846334972755885993987538505040245687403244294626184168563152440880853706909877403523346225628836032), (1,-28495916905439689700555325944227604935170061556592485939537093331128325438127556117221141345593367573904891018574174022158542632894865137479437772993913440819748564794402509847224082556295226319563949750408606036105735477079650894852325515088607686748632246698445675264175998065054153066620831967987891310188211154444780797825476257373104451407490304306824184091549338773906420818312326763820753891657257581693525188727234747543291925162552168820966793988367748410968712990222762771874670776342347032436030718303472820743689112608697425974895279989807371956721446832944749642500281171363591538732404221983776305071595505820152310798277997687987506438032979157758513177579489645536506647893712626761393709038407554144), (0,17829158749738771129971927678131511446103411397657339226031531609546942378977329428205418884815212285818935640845006429174180455052589512488238434755410838345007309848804336197648561979319573233452608515601752569935894293751750083058303549778924728500404193879143694552102260734155133566637052817609460254959203702351059901924388202086424672161359324190416441288837323487893241378169909017388328533329144021118197994869315001353037638269602176321592859751522301889741124018429262146699180217174895072966866603058842515578060276672097934591318809165935441123977999090001801565390187868011229050829848491968565766452514238707380116009263234829495548259858903481118839555137706103935645900668227482507296455735898540625)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow835, specialRow351, specialRow633, specialRow3, specialRow352, specialRow708, specialRow526, specialRow4, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow11, specialRow12, specialRow13, specialRow14, specialRow15, specialRow942, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow943, specialRow944, specialRow23, specialRow24, specialRow362, specialRow889, specialRow638, specialRow364, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow892, specialRow41, specialRow42, specialRow893, specialRow44, specialRow533, specialRow46, specialRow945, specialRow946, specialRow48, specialRow49, specialRow841, specialRow371, specialRow52, specialRow535, specialRow844, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow375, specialRow538, specialRow377, specialRow642, specialRow947, specialRow948, specialRow63, specialRow845, specialRow67, specialRow68, specialRow540, specialRow382, specialRow69, specialRow383, specialRow846, specialRow949, specialRow847, specialRow70, specialRow72, specialRow73, specialRow542, specialRow384, specialRow711, specialRow950, specialRow74, specialRow386, specialRow714, specialRow544, specialRow545, specialRow387, specialRow77, specialRow78, specialRow547, specialRow81, specialRow82, specialRow951, specialRow952, specialRow85, specialRow774, specialRow87, specialRow392, specialRow89, specialRow90, specialRow849, specialRow91, specialRow394, specialRow95, specialRow646, specialRow96, specialRow97, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow107, specialRow647, specialRow111, specialRow114, specialRow115, specialRow117, specialRow118, specialRow648, specialRow120, specialRow401, specialRow555, specialRow123, specialRow953, specialRow127, specialRow130, specialRow650, specialRow723, specialRow133, specialRow652, specialRow415, specialRow653, specialRow564, specialRow145, specialRow147, specialRow954, specialRow955, specialRow568, specialRow956, specialRow655, specialRow152, specialRow420, specialRow657, specialRow154, specialRow423, specialRow156, specialRow790, specialRow425, specialRow957, specialRow958, specialRow427, specialRow959, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow577, specialRow662, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow664, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow906, specialRow175, specialRow177, specialRow180, specialRow181, specialRow581, specialRow184, specialRow187, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow582, specialRow583, specialRow195, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow466, specialRow199, specialRow204, specialRow207, specialRow208, specialRow209, specialRow212, specialRow215, specialRow216, specialRow217, specialRow218, specialRow961, specialRow468, specialRow220, specialRow221, specialRow222, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow962, specialRow963, specialRow964, specialRow965, specialRow966, specialRow967, specialRow968, specialRow969, specialRow970, specialRow971, specialRow972, specialRow973, specialRow974, specialRow975, specialRow976, specialRow977, specialRow978, specialRow979, specialRow980, specialRow981, specialRow982, specialRow983, specialRow984, specialRow985, specialRow986, specialRow298, specialRow987, specialRow988, specialRow989, specialRow990, specialRow697, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow315, specialRow699, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow337, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow991, specialRow992, specialRow993, specialRow994]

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

end MartonPFR.Certificate.Klbranch12.R5
