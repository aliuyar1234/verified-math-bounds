import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch16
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46

open Convexity

namespace MartonPFR.Certificate.Branch16.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,102,104,44,528,527,526,142,50,85,643,119,96,19,5,135,71,68,69,62,4,64,60,105,275,403,9,283,284,210,26,28,8,645,22,639,446,447,448,449,450,451,452,453,426,454,294,145,455,456,405,457,239,98,460,252,20,462,110,459,458,274,61,536,533,561,557,538,461,463,464,465,130,295,186,128,368,224,46,108,151,178,691,155,70,156,72,18,30,12,29,73,539,541,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,66,103,481,14,15,84,16,113,57,55,114,59,116,537,545,530,122,90,123,37,47,647,648,490,81,80,93,126,127,532,45,491,492,493,129,693,466,694,132,133,158,487,139,140,141,25,117,138,412,413,111,143,144,498,499,390,226,500,154,38,501,502,503,486,504,655,656,657,658,659,505,427,546,540,547,534,223,196,350,675,683,171,172,166,702,742,743,173,474,227,475,509,510,408,386,387,520,514,515,516,517,736,737,676,6,181,518,662,663,664,553,554,665,666,667,521,392,393,91,82,401,402,220,221,529,692,396,531,535,488,542,543,222,544,674,548,167,550,681,7,17,229,551,230,24,153,232,556,246,650,555,415,416,684,441,695,696,240,685,697,698,242,261,559,11,245,562,257,136,558,565,686,566,248,699,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-2940254721418975290269353238000104143261854076334632361228266507534449407037929512734577689348855822635250606105262131563664642010548919390912222601496831949212487236659492427009834961163927481775396602033206073464031383292981644720214907122964939846543814443114163120330112040509267762568349103027831320901691924171536161432107718884223385139978705116046585487429136360966852785330769088478203213361868748326983658333348703934972862267999598321957361424346390625272783378362980046861064585766947636605422865985187187364201867140278840359734746696487533854952685148864406591045321311054564352256570403943250684937524454377272633095078206448610117189437047730497291633626628396857398640668476598047728707015881147023029578491044861268523739589517198), (1,-522421611867968176020820531333751246369569917908151405640194162523922394561909323160823402184930043712882685468568478907437001363232527441432977437675950233536655010197706329161407868046136887950717615944494319870225212548954816755786556467932960765948992925081688312989809707101207565543729772827104057459729248194664925633148692954167541758036099191515005256660792682351503982809484459848630927410610238089955774302881615786208612803989952101218939006759135090522514873916389159110837304297619129530709056963226207859210995407982168265805697011462827438270161002022112630362002394698339766370030240012871373275638102196681960629117626157047260179608374427926131136516208332120791517395419434544494661826646269359683482953844530976577928263176243), (0,275895121289850220675044838423909174595474087021184942419071496618528941501842371248563362146927130253373806033808870765843803538838174564191013574800781437986128381384100708899933918000706840140960309664050673740296124475053069434109936120281174143123825332774219663341688447460217806038031440524555163504069029249011048682336619002009480007243818835409221004472114655535911359071775152506544028655679081955142388254413094519117170020199123959656828418743980417772616713346044867275449207751486769357671190355929616019389099138018280930769608211531729177652374551513638375568567064821556851888300656767811771887819541603042467957112879397749723924560197664349203930091664817729375417617639979376306486055666557161840124110564759931842865396821875)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow761, commonRow3, commonRow4, commonRow368, commonRow918, commonRow7, commonRow370, commonRow8, commonRow538, commonRow9, commonRow10, commonRow11, commonRow377, commonRow12, commonRow13, commonRow378, commonRow14, commonRow698, commonRow15, commonRow16, commonRow381, commonRow18, commonRow1047, commonRow827, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow33, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow396, commonRow41, commonRow398, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow57, commonRow58, commonRow60, commonRow62, commonRow404, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow770, commonRow70, commonRow550, commonRow71, commonRow638, commonRow1095, commonRow73, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow414, commonRow78, commonRow416, commonRow417, commonRow80, commonRow82, commonRow418, commonRow925, commonRow554, commonRow419, commonRow555, commonRow83, commonRow85, commonRow86, commonRow87, commonRow423, commonRow89, commonRow90, commonRow424, commonRow641, commonRow91, commonRow93, commonRow96, commonRow776, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow114, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow120, commonRow778, commonRow121, commonRow123, commonRow439, commonRow881, commonRow129, commonRow443, commonRow131, commonRow132, commonRow133, commonRow1055, commonRow137, commonRow708, commonRow1056, commonRow780, commonRow648, commonRow451, commonRow150, commonRow152, commonRow154, commonRow155, commonRow156, commonRow931, commonRow159, commonRow1059, commonRow164, commonRow1096, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow172, commonRow173, commonRow176, commonRow573, commonRow177, commonRow656, commonRow183, commonRow720, commonRow574, commonRow1013, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow192, commonRow196, commonRow462, commonRow197, commonRow198, commonRow577, commonRow578, commonRow788, commonRow789, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow790, commonRow660, commonRow580, commonRow581, commonRow582, commonRow583, commonRow208, commonRow209, commonRow791, commonRow211, commonRow584, commonRow213, commonRow214, commonRow215, commonRow724, commonRow480, commonRow725, commonRow220, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow280, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow586, commonRow587, commonRow1062, commonRow1097, commonRow1098, commonRow1099, commonRow1100, commonRow1101, commonRow1102, commonRow1103, commonRow1104, commonRow1105, commonRow1106, commonRow1073, commonRow1107, commonRow1108, commonRow1109, commonRow1110, commonRow1111, commonRow1112, commonRow1113, commonRow1081, commonRow1114, commonRow1115, commonRow1116, commonRow1117, commonRow510, commonRow1118, commonRow1119, commonRow1120, commonRow1121, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow534, commonRow1122, commonRow1123, commonRow1124, commonRow1094]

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

end MartonPFR.Certificate.Branch16.R5
