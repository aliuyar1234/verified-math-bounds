import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch15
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
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46

open Convexity

namespace MartonPFR.Certificate.Klbranch15.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,784,239,98,3,792,93,81,19,5,135,229,30,111,9,26,27,785,60,105,275,403,24,15,25,283,284,210,29,22,44,440,645,639,446,447,448,452,453,426,454,405,457,451,449,458,459,460,252,450,462,62,110,461,463,464,465,294,130,295,102,477,499,223,186,368,224,46,108,151,178,691,155,68,70,156,72,73,539,541,35,471,120,86,473,88,39,380,381,382,476,478,479,480,101,66,103,534,548,47,699,501,646,14,84,16,113,114,55,116,537,545,69,122,90,123,124,61,427,274,540,481,490,80,126,127,547,532,45,491,492,493,129,693,466,694,487,8,4,546,498,139,140,141,117,138,412,413,143,144,702,145,390,226,500,154,557,558,561,544,538,38,502,503,486,504,158,505,533,20,196,350,675,683,171,172,166,173,474,475,49,227,509,510,682,514,515,165,518,520,389,391,455,521,392,393,522,523,524,525,526,527,401,402,220,221,28,10,519,529,530,692,396,531,535,536,488,542,543,222,167,550,655,681,408,91,551,7,552,553,554,555,208,556,119,230,153,232,82,415,416,684,441,695,696,559,37,242,261,11,245,562,257,685,565,686,104,566,256,149,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1], [(2,-587881394523867394209233546116405720512659602104106282678325920691795356919659801080141120889092276615648800013772489608986186106133539782439682783599805475582274311363443494015101734034949997143748810926026575449364089207909559607869594566237097279182390804521698355798796142751553037946575983634906526447831074684037064057428506593706639011949292848907372514663895887623385232477434065417396116351270822079059180346457985789758788616908023922323308579642007777092175049431786103880855461455317607468961738451628406070899748639475232623084510985092611627795302814464634157732183734216509776775171469628682124533758841728089982082028046584898253962078375035538940808638058564404887715175853176), (1,-98823743097613287694963665931195576523770754156421813610562854770454854519339947426538289689397306023571295144658516876769601088997637508739090149643495428525342303583168875449225370937519936539860294177622121630227817952741543863868544154225928386469776976416610579320933025567645259873967836905614711148698849647522637135610714460894633616059948618580040164700987152470150272209106207535536133426194971275737172284419833861778089609801036680195867947995018951851992245842548926753405150635211244558158111022493821270092914068020128135380378167484925473382375990199824078970546459799096791254549848144858423320787447071673921886498148469106503006267493919256601355544511214620707484530046760), (0,53649194729513659075424349820312867347785202214408388862570524917408823671409790464248675257867575112812712589802514494804123897872678553554772998583926442561448292729763681467666542104534213661365124895263441105481469124946746559240578602649792595446301181119115943885337833246989387439213670233562307235959103463237969862090548194737449140289396117934608365756161060897089201960165633037298983081202193395798828953901970669282915489643300907123583649159583860155429334974028850523772199940316254214735784751221308082962631522377397905113029082995269808016432777079467758922246130568691463076518402103442019351420538929752611202227458080445505142014182616856723836356280864187204453652865125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow352, specialRow526, specialRow4, specialRow528, specialRow354, specialRow6, specialRow766, specialRow7, specialRow355, specialRow356, specialRow357, specialRow13, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow23, specialRow24, specialRow25, specialRow362, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow368, specialRow42, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow771, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow377, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow69, specialRow383, specialRow846, specialRow847, specialRow72, specialRow542, specialRow384, specialRow74, specialRow899, specialRow386, specialRow544, specialRow387, specialRow76, specialRow77, specialRow79, specialRow81, specialRow82, specialRow951, specialRow548, specialRow391, specialRow774, specialRow392, specialRow90, specialRow91, specialRow395, specialRow550, specialRow551, specialRow94, specialRow95, specialRow1043, specialRow1080, specialRow96, specialRow97, specialRow553, specialRow98, specialRow99, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow648, specialRow120, specialRow401, specialRow555, specialRow557, specialRow125, specialRow1081, specialRow1082, specialRow404, specialRow405, specialRow406, specialRow407, specialRow410, specialRow133, specialRow414, specialRow1046, specialRow564, specialRow565, specialRow419, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow157, specialRow158, specialRow571, specialRow425, specialRow427, specialRow959, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow167, specialRow442, specialRow169, specialRow170, specialRow664, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow666, specialRow580, specialRow180, specialRow181, specialRow581, specialRow182, specialRow183, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow795, specialRow668, specialRow960, specialRow582, specialRow195, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1005, specialRow730, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1083, specialRow1084, specialRow1085, specialRow1086, specialRow1087, specialRow1088, specialRow1089, specialRow1090, specialRow1091, specialRow1092, specialRow1093, specialRow1094, specialRow1095, specialRow1096, specialRow1097, specialRow1098, specialRow1099, specialRow1100, specialRow1101, specialRow1102, specialRow1103, specialRow1104, specialRow1105, specialRow298, specialRow1106, specialRow1107, specialRow1108, specialRow1109, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow1111, specialRow1112, specialRow1113, specialRow1114, specialRow1115]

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

end MartonPFR.Certificate.Klbranch15.R5
