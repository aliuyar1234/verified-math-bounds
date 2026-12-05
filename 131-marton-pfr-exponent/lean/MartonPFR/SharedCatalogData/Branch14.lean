import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch14
import MartonPFR.CommonCatalogData.Library
import MartonPFR.SharedCatalogData.Library
import MartonPFR.ResolvedData.Common0
import MartonPFR.ResolvedData.Common1
import MartonPFR.ResolvedData.Common2
import MartonPFR.ResolvedData.Common3
import MartonPFR.ResolvedData.Common4
import MartonPFR.ResolvedData.Common5
import MartonPFR.ResolvedData.Common6
import MartonPFR.ResolvedData.Common7
import MartonPFR.ResolvedData.Common8
import MartonPFR.ResolvedData.Common9
import MartonPFR.ResolvedData.Common10
import MartonPFR.ResolvedData.Common11
import MartonPFR.ResolvedData.Common12
import MartonPFR.ResolvedData.Common13
import MartonPFR.ResolvedData.Common14
import MartonPFR.ResolvedData.Common15
import MartonPFR.ResolvedData.Common16
import MartonPFR.ResolvedData.Common17
import MartonPFR.ResolvedData.Common18
import MartonPFR.ResolvedData.Common19
import MartonPFR.ResolvedData.Common20
import MartonPFR.ResolvedData.Common21
import MartonPFR.ResolvedData.Common22
import MartonPFR.ResolvedData.Common23
import MartonPFR.ResolvedData.Common24
import MartonPFR.ResolvedData.Common25
import MartonPFR.ResolvedData.Common26
import MartonPFR.ResolvedData.Common27
import MartonPFR.ResolvedData.Common28
import MartonPFR.ResolvedData.Common29
import MartonPFR.ResolvedData.Common30
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common41
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43

open Convexity

namespace MartonPFR.Certificate.Branch14.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,427,7,8,98,119,643,17,12,18,142,50,85,96,436,70,19,5,135,171,84,172,229,30,111,105,275,403,60,9,283,284,210,29,437,438,439,26,22,44,440,645,639,446,447,448,452,453,426,454,294,145,455,456,405,457,451,449,458,459,460,252,20,450,462,62,110,461,463,464,465,186,128,368,224,46,108,151,178,691,155,68,156,72,73,539,534,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,548,14,15,16,113,57,55,114,59,116,537,545,69,122,90,45,466,486,487,488,61,274,540,481,37,47,647,648,81,80,93,126,127,547,532,491,492,493,129,693,694,131,132,64,133,130,139,140,141,25,117,138,412,413,143,144,499,390,226,500,490,154,230,38,501,502,503,504,124,655,656,657,658,659,505,223,196,350,4,498,533,535,675,683,166,173,174,175,176,177,474,227,475,407,408,682,520,728,192,514,515,729,730,213,181,516,517,662,663,664,521,392,393,401,402,220,221,28,526,527,529,530,295,692,396,531,536,538,541,542,543,222,544,546,674,167,550,518,551,553,554,555,389,677,391,678,91,24,153,232,82,556,415,416,684,104,441,695,696,240,239,242,261,559,11,245,561,557,562,257,685,558,565,686,566,248,699,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-4652686961373394177793444125520568835446742239266544873248799649518043701127770819870661652316891082734177369598891715172296982071154082893854261792713343858543561479602828716525530400172475350949495551873297694709539668736393093048112094606689875891347577586756672142444716317522289780849848287787979664997383249916722818690489376801161145369021878217111664932643029624654191312612008723450286196588193392197312111019828147710987826596503193535913962648361463403965908962789903923752368213471096311217759880398201364957853849534882264490723235360406451595686372059696143626353738122487650529820933600547639636600239151921584605269193318601168424145377795486082408926617107865413927918362872888193507894), (1,-689200000821401451032959373028266713116144548338838959898874812942232723953908707642778402214078715510399460460271690891733026422955273091572703465667069297550376326941330937858167834407325774819777891180805010324137732101993249562343525221084161445025421932710837563418018689220694508378445669439704661166770445376413101332226681042134165399810674706206966988625048484016011074055900416124704562579624494710892262313441766314798284182211641624022966665951091008928663062184353267589719845719908383103432916300181986035646846361150511176018843112857319494919216716905991474220998379402296891211929142799199496639049887184103060591266194172678727548632985875136810373666284982600422708968890495266277906), (0,392622517717254857274473890328984010944795079997445138941938506746881959317769155127303491972415191487038629714690873210958027191653862712410992703179179689203962415937551104832494632524988141067201446797586014464438534515364127723098922796200851141200198118599671209687163675656484457439533592103528221565861708749929333229913669724301898142629725992137597300219193752834371944248324322939352379115048635771954737980597017818144632833171050917328488282643290303979167165164056071532013245173095699287281630328994301809060927997725563484757157236912885524112860191700065381364832875271261325933030438536253679564980448509265822297072575788286459193362593408553053498561228564047385140145675218606325000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow1, commonRow2, commonRow365, commonRow3, commonRow4, commonRow367, commonRow368, commonRow967, commonRow370, commonRow8, commonRow539, commonRow371, commonRow372, commonRow9, commonRow10, commonRow377, commonRow12, commonRow13, commonRow378, commonRow14, commonRow379, commonRow15, commonRow16, commonRow540, commonRow381, commonRow18, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1008, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow1009, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow831, commonRow41, commonRow44, commonRow634, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow58, commonRow60, commonRow1010, commonRow62, commonRow402, commonRow404, commonRow63, commonRow64, commonRow65, commonRow66, commonRow770, commonRow70, commonRow1011, commonRow771, commonRow550, commonRow71, commonRow73, commonRow772, commonRow74, commonRow701, commonRow702, commonRow76, commonRow551, commonRow77, commonRow552, commonRow78, commonRow416, commonRow833, commonRow80, commonRow834, commonRow82, commonRow773, commonRow553, commonRow418, commonRow83, commonRow85, commonRow556, commonRow423, commonRow89, commonRow91, commonRow93, commonRow557, commonRow96, commonRow97, commonRow926, commonRow776, commonRow99, commonRow100, commonRow102, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow430, commonRow431, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow114, commonRow558, commonRow117, commonRow119, commonRow777, commonRow121, commonRow122, commonRow123, commonRow440, commonRow129, commonRow443, commonRow444, commonRow131, commonRow134, commonRow135, commonRow136, commonRow565, commonRow883, commonRow1012, commonRow838, commonRow782, commonRow451, commonRow150, commonRow152, commonRow154, commonRow155, commonRow156, commonRow160, commonRow568, commonRow161, commonRow455, commonRow162, commonRow839, commonRow164, commonRow166, commonRow786, commonRow456, commonRow168, commonRow169, commonRow171, commonRow172, commonRow173, commonRow176, commonRow573, commonRow177, commonRow656, commonRow183, commonRow720, commonRow575, commonRow1013, commonRow657, commonRow186, commonRow576, commonRow187, commonRow191, commonRow192, commonRow194, commonRow658, commonRow196, commonRow197, commonRow198, commonRow577, commonRow463, commonRow464, commonRow788, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow660, commonRow580, commonRow722, commonRow583, commonRow208, commonRow209, commonRow211, commonRow212, commonRow213, commonRow214, commonRow215, commonRow724, commonRow976, commonRow1014, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow280, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1017, commonRow1018, commonRow1019, commonRow980, commonRow1020, commonRow1021, commonRow1022, commonRow1023, commonRow1024, commonRow1025, commonRow1026, commonRow1027, commonRow988, commonRow1028, commonRow1029, commonRow1030, commonRow1031, commonRow1032, commonRow1033, commonRow1034, commonRow996, commonRow1035, commonRow1036, commonRow1037, commonRow510, commonRow1038, commonRow1039, commonRow1040, commonRow1041, commonRow316, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow324, commonRow519, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow1042, commonRow1043, commonRow1044, commonRow1045, commonRow1046]

theorem innerChecked : inner.sharedCheck rows columns.size (resolvedTerms signedData) := by
  apply inner.checkedResolved
  decide +kernel

theorem innerAssembled {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (val : OrdinaryValues (homogeneous w F) τ meanings x) (shared : SharedValues w F τ sharedMeanings x)
    (cl : ClusterValues w F τ sharedMeanings x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ commonContext.diagonal.value commonContext.general.value commonContext.points) : sparseValue inner.target x≤0 :=
  inner.withResolved rowsChecked rowsSize nonpositive signedData innerChecked w F sym τ ha val shared cl obj h

end MartonPFR.Certificate.Branch14.R5
