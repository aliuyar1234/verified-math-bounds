import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch13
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

open Convexity

namespace MartonPFR.Certificate.Klbranch13.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,17,12,18,142,50,85,784,239,98,3,792,93,81,71,68,69,5,105,275,403,60,24,15,25,19,9,283,284,210,27,28,29,30,22,440,645,639,446,447,448,449,450,451,452,453,426,454,405,457,458,459,460,252,462,537,490,461,463,464,465,186,368,224,46,108,151,178,691,561,427,531,546,155,70,156,72,73,539,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,66,103,534,548,62,4,535,110,14,84,16,113,114,55,116,545,807,122,90,123,124,61,274,540,481,396,80,126,127,547,532,45,491,492,493,129,693,466,694,131,132,64,133,487,130,498,139,140,141,117,138,412,413,111,143,144,787,702,145,390,226,500,154,557,558,544,538,503,486,504,135,474,674,505,533,499,223,20,196,350,675,683,171,172,166,173,174,175,176,177,47,37,501,508,227,475,509,510,408,386,387,38,682,514,515,165,518,778,779,455,521,392,393,401,402,220,221,529,530,295,692,536,488,542,543,222,167,550,655,523,525,551,681,553,554,555,91,229,556,119,230,208,153,232,82,246,181,650,415,416,684,441,695,696,240,559,242,261,11,245,562,257,685,565,686,566,248,699,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1], [(2,-215074737932613625839318212788483950396395450207997179314480759748514703110606105198855609754492565081964695714425828791713244068615003624956543094913395193760990693143341935941236605790282590562859715493363127192791515753941100190834496035429801431377849418333252600922558586388156233190126921963576383820266131250290375203542970997821500888033911868307893155631706599952185258705970607479836052384827164037044249341705719735248623623146237548290464299242778316165235454398385136746816777161868074079470536827520400672213627133562390431041593213839084867093347407018280294398889023358971839612389405756256367103324706460139991920436257595582255796362619607428113996859722491502756002551207208966959520), (1,-27892233165634974098933699493655068071067138778264719232089357724434454185755127399767383132690480952018829037550703409084033645659392517037793664597100041911825546517121971018646819657719179973950268857557546621766451150378677535584409633193316760385141444016435371393231257973407953383546181925120283761182471123511867482561951806136721006631415507459064341146734427309726993675241550861490399563740955432476836920033904849854365419953772831866272930454016998380963138650680385961462185176853849825684139958418985685964649532124840579936331209149024104325736942369346298508704849276892002116671086991346803526605465323692406038162714799607661782281991750112681485237681352386469994022020296857424208), (0,16781615174560841578100657973938943735279292483333532340502582880000434089036351774151712962371367016201281064245447382358216124065908366470900519511589324066697065140335060968076814762581285576634013119834957739548014921009904695041262259930609799863605788358770388990438179324386983434281013947932159619259961514521145305037281665587393006826818918286400266434368682340358720908352869668738668246929615339979427511661705294612622540721022142614141962451947571739944304015343381643927722967263093569043785957009588737695091607368849209292866017173649946628202174364967486132070949620858852954795859091564387760228197030947868233516636340160391212164336301166855065984440693261336009984331647831084375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1, specialRow835, specialRow351, specialRow3, specialRow352, specialRow526, specialRow5, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow944, specialRow23, specialRow26, specialRow27, specialRow364, specialRow995, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow368, specialRow893, specialRow44, specialRow533, specialRow996, specialRow46, specialRow945, specialRow49, specialRow841, specialRow370, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow375, specialRow377, specialRow63, specialRow67, specialRow379, specialRow68, specialRow999, specialRow382, specialRow69, specialRow383, specialRow846, specialRow847, specialRow541, specialRow72, specialRow542, specialRow384, specialRow950, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow75, specialRow77, specialRow78, specialRow79, specialRow81, specialRow82, specialRow951, specialRow716, specialRow548, specialRow391, specialRow774, specialRow86, specialRow90, specialRow91, specialRow395, specialRow94, specialRow95, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow99, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow648, specialRow120, specialRow401, specialRow720, specialRow123, specialRow900, specialRow130, specialRow649, specialRow132, specialRow410, specialRow133, specialRow1000, specialRow1001, specialRow562, specialRow140, specialRow142, specialRow565, specialRow1002, specialRow1003, specialRow419, specialRow655, specialRow1004, specialRow152, specialRow570, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow790, specialRow571, specialRow425, specialRow427, specialRow959, specialRow724, specialRow432, specialRow574, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow441, specialRow442, specialRow169, specialRow663, specialRow664, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow666, specialRow180, specialRow181, specialRow581, specialRow453, specialRow182, specialRow183, specialRow184, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow582, specialRow195, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow466, specialRow199, specialRow1005, specialRow855, specialRow467, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1011, specialRow1012, specialRow1013, specialRow1014, specialRow1015, specialRow1016, specialRow1017, specialRow1018, specialRow1019, specialRow1020, specialRow1021, specialRow974, specialRow1022, specialRow1023, specialRow1024, specialRow1025, specialRow1026, specialRow1027, specialRow1028, specialRow1029, specialRow983, specialRow1030, specialRow1031, specialRow1032, specialRow1033, specialRow298, specialRow1034, specialRow1035, specialRow1036, specialRow1037, specialRow505, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow337, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1038, specialRow1039, specialRow1040, specialRow1041]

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

end MartonPFR.Certificate.Klbranch13.R5
