import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch16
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
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47

open Convexity

namespace MartonPFR.Certificate.Klbranch16.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,22,19,190,528,104,44,142,50,85,784,239,98,105,275,379,3,26,5,135,71,68,69,9,283,284,210,27,28,8,29,30,437,438,439,645,639,446,447,448,449,450,451,452,453,426,454,405,457,458,459,460,252,462,62,110,461,463,464,465,186,368,224,46,108,151,178,691,155,70,156,72,73,539,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,534,548,14,15,84,16,113,57,55,114,59,116,537,545,122,90,123,124,61,427,60,274,540,481,490,81,80,93,126,127,547,532,45,491,492,493,129,693,466,694,131,132,64,133,487,130,4,546,498,139,140,141,497,223,25,117,138,412,403,413,111,143,144,787,499,702,47,227,49,145,390,226,500,154,557,558,561,544,538,38,501,502,503,486,504,474,674,505,533,20,196,350,675,683,171,172,166,167,173,174,175,176,177,475,509,510,408,682,526,527,514,515,165,193,194,195,518,520,553,554,407,665,666,667,455,521,392,393,91,82,401,402,220,221,529,530,295,692,396,531,535,536,488,542,543,222,550,655,681,523,525,780,781,7,182,229,389,386,391,387,551,119,230,208,153,232,556,24,555,415,416,684,441,695,696,240,37,242,261,559,11,245,562,257,685,565,686,566,248,699,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1], [(2,-12384950773960876963824331736390957101694344508755475046336880181429722021797297293360566390321831379512364281092118013916266024340363025461526347807809452265067482233850873661145936767545289389677000881546989606458505639239915183338543063722390217848097026861577204649871492416573752308477125202773642252386941937623433862335968107336275993799523865418773079638294611390280490875908193465975869778170264825088323402752341625572899978972038342195191569430615136107717105968080394190685772886665027772082620322929524509396104485660661314019035903521802266206782373283055230547346697043016894852800602493026159666514436751395417876961341123357650041813263288087151102110), (1,-2200545609500437509040937039735401712822842282889529763520258711058193498652431702742196878326803778106671471276674683361972457742689227940464890753818053228631954463104405157775527191917748842502842499185142032074782423991102577362828914713301619334936392482849781143376927312163881395197317412673911491328748290299531490116529934992050822414244361835932717401086245914506519097307765148533574493544144908851197669972408945335618115561278306722225046475610166972816917180558939176807314599378001589303382270009737209461424223138006913711966064972266068573095959018584273666638797584711918659614291353473952686216645136413901170890654617703397118943951309607703534404), (0,1166412988872027364502306737005824365690287015946674705585948863558662934655894587516288644335463447029077398472299453165731394210496295411057471672698247898940723918561671437265043315904395778356991703810415959962665742463388213225528675766224787582074992592991084924644818421674604080640309346718277267050517203233085902636665834005037329990286841251884530213484299744395577115278399392199708578904842751212451602387415874944650755456643195084388790928543247466877977058534076965555463824921937065385222984821556258562669256162944532863845268208100794945751487025621598030269420777520683107487630761466570872715180638123028472701448883700310166695274424887612304375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow633, specialRow3, specialRow352, specialRow708, specialRow4, specialRow5, specialRow7, specialRow8, specialRow355, specialRow9, specialRow357, specialRow13, specialRow358, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow21, specialRow22, specialRow23, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow368, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow844, specialRow56, specialRow57, specialRow373, specialRow59, specialRow60, specialRow375, specialRow538, specialRow377, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow1042, specialRow68, specialRow382, specialRow69, specialRow383, specialRow846, specialRow847, specialRow72, specialRow542, specialRow384, specialRow385, specialRow74, specialRow712, specialRow386, specialRow544, specialRow75, specialRow644, specialRow76, specialRow77, specialRow79, specialRow715, specialRow547, specialRow81, specialRow82, specialRow951, specialRow716, specialRow390, specialRow548, specialRow391, specialRow774, specialRow87, specialRow1116, specialRow90, specialRow91, specialRow394, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow553, specialRow98, specialRow99, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow117, specialRow120, specialRow401, specialRow720, specialRow555, specialRow123, specialRow127, specialRow129, specialRow405, specialRow406, specialRow408, specialRow409, specialRow133, specialRow137, specialRow1001, specialRow1117, specialRow414, specialRow1118, specialRow140, specialRow564, specialRow147, specialRow566, specialRow419, specialRow569, specialRow655, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow571, specialRow161, specialRow427, specialRow428, specialRow959, specialRow724, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow438, specialRow575, specialRow440, specialRow577, specialRow578, specialRow441, specialRow169, specialRow663, specialRow664, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow666, specialRow580, specialRow175, specialRow180, specialRow452, specialRow181, specialRow581, specialRow453, specialRow182, specialRow183, specialRow184, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow729, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow466, specialRow198, specialRow199, specialRow1005, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1083, specialRow1119, specialRow1120, specialRow1121, specialRow1122, specialRow1123, specialRow1124, specialRow1125, specialRow1126, specialRow1127, specialRow1128, specialRow1094, specialRow1129, specialRow1130, specialRow1131, specialRow1132, specialRow1133, specialRow1134, specialRow1135, specialRow1102, specialRow1136, specialRow1137, specialRow1138, specialRow1139, specialRow298, specialRow1140, specialRow1141, specialRow1142, specialRow1143, specialRow505, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow1144, specialRow1145, specialRow1146, specialRow1115]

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

end MartonPFR.Certificate.Klbranch16.R5
