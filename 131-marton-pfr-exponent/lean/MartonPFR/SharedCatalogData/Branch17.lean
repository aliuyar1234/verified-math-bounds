import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch17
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
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49

open Convexity

namespace MartonPFR.Certificate.Branch17.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,119,96,643,7,8,98,142,50,85,105,275,379,3,26,71,68,69,62,4,64,60,19,9,283,284,210,27,28,437,438,439,22,44,440,639,645,744,745,405,446,447,448,452,453,426,457,458,459,460,252,454,239,462,110,274,61,536,533,561,557,538,461,463,464,465,294,130,295,20,186,128,368,5,224,46,108,151,178,691,155,70,156,72,18,30,12,29,73,451,450,539,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,100,481,47,699,501,646,14,15,84,16,113,57,55,114,59,116,537,545,530,122,466,486,135,488,90,37,647,648,490,81,80,93,126,127,449,532,45,491,492,493,455,692,129,693,694,133,487,139,140,141,25,117,138,412,403,413,111,143,144,406,158,145,746,222,498,499,227,49,390,226,500,747,748,154,91,157,503,504,124,505,427,546,540,547,534,229,749,223,196,350,750,675,683,171,172,166,167,173,508,474,475,509,510,386,387,514,515,516,517,518,520,521,392,393,82,522,523,524,525,526,527,220,221,529,396,531,535,542,543,544,548,550,655,681,408,551,230,401,402,553,554,555,244,679,680,17,147,24,153,232,181,38,556,104,528,415,416,684,558,441,695,696,242,261,559,562,257,685,241,565,686,566,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1], [(2,-2899408296230858897798207180531285192321531676531492669488452783569129566761552241259016596459817586818764376979969750940164828202445448314569761353470075649922949152882373237025781275927329087025055443642618770849351556569314635248238205060350623686245066273239907106366272999693900360389283046750282919822750455921019773126203997071556829982427034935534783441167998800909814740152998204784996084416886186139148846700811001838974026395877664420917192529516234865153713927948032138053410588729617496074787235726076939664703174534119373756450891261945272324474132085017901729711933243138078700117004931457919965960829761476601790451833466429376313892672297868871058604336351245920430353723212157663652736145267082597923937992194404945497930354), (1,-597659676326264531160520375664469443216109325798667818548634583272462349599080774671808509580293648625470514885545821488390071051936129948231567348654723645290187320741515482156034874620942842134388533326248081197631275749117120770577866633309578867058455568023418193281663302827693803253954706963422828460382895210331261590502564840750275094276290918875367532653023649008312185175394035628313718228822126576093174842774442383635368051081845643064857915122516381269852731711096076335470135191030522702212680013568831490416022111299831166250751357651118192101187989524453477590398365038070485645038837465506536667389695280309487850656427466961977968076322695921383878837289172671194191609949604117634816537887161294814654009942085575201559651), (0,295245824338868390698327918255244146934447847203454841822552828000523171470779503441617377193382424620196614375578243025188145584173450061285734711750220079702394269629529806198946901035693757976990707541761871962169711062387776034312245197806145255964343207564853764766883132338478082735221628472123860280034001092366468013757528730664960325583439524302350945132230952398656398735797127042926037212851065247840250722494037434383443262029185923787457672470400697470390960016556896336002190875236764048198202674830073989746075895320657921778006541560012178924372472717094719656977824826439702372763409385783238656593878109901777688721235086232020643274086476437597675254298718371031448596670574023383431614690146604521701030848005069388237500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1125, commonRow2, commonRow3, commonRow1126, commonRow4, commonRow918, commonRow7, commonRow8, commonRow538, commonRow371, commonRow372, commonRow1127, commonRow1128, commonRow9, commonRow10, commonRow377, commonRow378, commonRow379, commonRow15, commonRow630, commonRow381, commonRow18, commonRow1047, commonRow827, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow766, commonRow41, commonRow398, commonRow44, commonRow919, commonRow45, commonRow544, commonRow635, commonRow545, commonRow46, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow1129, commonRow57, commonRow58, commonRow769, commonRow60, commonRow1130, commonRow62, commonRow549, commonRow63, commonRow64, commonRow922, commonRow66, commonRow67, commonRow68, commonRow1131, commonRow770, commonRow70, commonRow1132, commonRow550, commonRow71, commonRow1133, commonRow73, commonRow408, commonRow74, commonRow409, commonRow1134, commonRow412, commonRow551, commonRow413, commonRow77, commonRow414, commonRow416, commonRow80, commonRow418, commonRow555, commonRow83, commonRow422, commonRow423, commonRow89, commonRow90, commonRow641, commonRow425, commonRow426, commonRow93, commonRow96, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow107, commonRow108, commonRow432, commonRow109, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow117, commonRow118, commonRow119, commonRow778, commonRow1135, commonRow121, commonRow122, commonRow124, commonRow439, commonRow440, commonRow128, commonRow129, commonRow1136, commonRow443, commonRow444, commonRow131, commonRow1137, commonRow132, commonRow133, commonRow1055, commonRow563, commonRow140, commonRow708, commonRow1056, commonRow1138, commonRow711, commonRow451, commonRow150, commonRow152, commonRow154, commonRow155, commonRow156, commonRow159, commonRow1139, commonRow455, commonRow652, commonRow1140, commonRow456, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow572, commonRow176, commonRow573, commonRow183, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow196, commonRow462, commonRow197, commonRow198, commonRow577, commonRow1141, commonRow721, commonRow1142, commonRow787, commonRow465, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow581, commonRow582, commonRow209, commonRow791, commonRow211, commonRow724, commonRow480, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1143, commonRow1144, commonRow1145, commonRow1146, commonRow1147, commonRow1148, commonRow1149, commonRow1150, commonRow1151, commonRow1152, commonRow1153, commonRow1154, commonRow1155, commonRow1156, commonRow1157, commonRow1158, commonRow1159, commonRow1160, commonRow1161, commonRow1162, commonRow1163, commonRow1164, commonRow1165, commonRow1166, commonRow1167, commonRow1168, commonRow1169, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1171, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow1172, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow1173, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1174, commonRow1175, commonRow1176, commonRow1177, commonRow1178]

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

end MartonPFR.Certificate.Branch17.R5
