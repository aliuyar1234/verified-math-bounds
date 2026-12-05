import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch21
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
import MartonPFR.ResolvedData.Common30
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common55

open Convexity

namespace MartonPFR.Certificate.Branch21.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,98,119,643,7,8,102,104,44,528,527,526,17,12,18,142,50,85,96,436,70,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,28,29,182,139,171,22,440,645,639,446,447,448,449,450,451,452,453,426,454,405,457,458,459,460,252,462,62,110,274,61,536,533,561,557,538,461,463,464,465,294,130,295,455,160,692,20,186,128,368,224,46,108,151,178,691,155,68,156,72,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,4,498,481,47,90,222,223,699,501,646,14,15,84,16,113,57,55,114,59,116,537,545,530,69,122,466,486,488,490,81,80,93,126,127,539,532,45,491,492,493,129,693,694,487,140,141,25,117,138,547,542,548,412,413,143,144,406,158,145,390,226,500,154,230,91,157,38,502,503,504,124,505,427,546,540,534,541,196,350,165,166,675,683,172,173,37,508,474,475,49,227,509,510,520,703,704,728,192,514,515,729,730,516,517,6,181,519,518,665,666,667,521,392,393,82,401,402,220,221,523,525,529,499,396,531,535,543,544,167,550,655,408,123,193,194,195,556,553,554,555,24,551,407,244,679,680,147,153,232,681,415,416,239,684,441,695,696,242,261,559,558,254,562,257,685,565,686,566,256,149,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-5052094727368377146601084730584126188916601764510774330260516175454487865796789226501750507188189011627440796345431208279593696074276706419320265726279440196335226951598161197301857933460977627948428707785704254269256940976702176813934710496635677527164970230718538867006086983441625339768709430797507239925803518694092431867568767264949307909935624717948830337576138062754487946555386380843725802866450281840695060302601080709099123179164085974381146567280975236130333671071756175647236248379337554226348106148450925167198454650159482566508592901374450812705479331696648662707788667761523348293736351197377767865210308642080041358064436827186537798988688460300074944365646300121082608612447357448839592294764450772150746824505399808), (1,-1260674141599197599374348243281012051159756240525487240057601439103060869145196075537463445626080279749379545283720919631177411124811222516008183981894524170872888353626267461645666850145857766510758763431001014314087381332408656516745464687042852279818418862778254942876700177817014861641626194875151613308596195438539411781571341112972852670866292952675521317582347687483992571597670763270921252511012291428974622552956446295923395589789994472241022028209266639915680863807168768200972243602220919250151748813914841432903492950471641104214996156006079489614192287210540598952693534569668304083736064470278391575900711779454116416253527598115686591228768335070076546026163951865570854741800985435243608909670931744294757898793294336), (0,566783126892648386575420516229304166877742804149548068253336072012620366630311987406416523016813481693758600939985011296656064807608537068347415609599643776499122042163882850757434387014044627125236688745446910578727060463936505263969243160065307355399529093825488307278320435176172577616632738759118402732679342668792517088318177652836342559279099979815661729562462432671931189592768056659448523906647519699702682753690267718789421778745701898819365975946604876101204610601208762279865962478889181422089140663811752877252226154268292938607830125766874136938491505762557018007298873149845797070794738540537012157735465327261485987192732729750682644966261971252781079796029771638395619878641255110198048521310100224211460193157284375)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow2, commonRow761, commonRow365, commonRow3, commonRow4, commonRow367, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow372, commonRow9, commonRow10, commonRow11, commonRow377, commonRow12, commonRow378, commonRow14, commonRow379, commonRow15, commonRow381, commonRow18, commonRow1047, commonRow827, commonRow19, commonRow20, commonRow633, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow1293, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow766, commonRow398, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow636, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow60, commonRow62, commonRow402, commonRow549, commonRow404, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow924, commonRow550, commonRow71, commonRow73, commonRow408, commonRow1294, commonRow74, commonRow409, commonRow76, commonRow551, commonRow413, commonRow77, commonRow78, commonRow639, commonRow416, commonRow833, commonRow80, commonRow834, commonRow418, commonRow554, commonRow420, commonRow83, commonRow421, commonRow422, commonRow87, commonRow556, commonRow423, commonRow89, commonRow90, commonRow641, commonRow91, commonRow93, commonRow427, commonRow96, commonRow98, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow558, commonRow117, commonRow119, commonRow560, commonRow1295, commonRow121, commonRow1219, commonRow126, commonRow972, commonRow644, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow1260, commonRow645, commonRow137, commonRow138, commonRow1297, commonRow139, commonRow140, commonRow1298, commonRow647, commonRow929, commonRow838, commonRow451, commonRow152, commonRow154, commonRow155, commonRow652, commonRow839, commonRow932, commonRow456, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow174, commonRow176, commonRow573, commonRow720, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow1060, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow462, commonRow197, commonRow198, commonRow199, commonRow463, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow580, commonRow582, commonRow208, commonRow209, commonRow211, commonRow584, commonRow724, commonRow480, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1299, commonRow1300, commonRow1301, commonRow1302, commonRow1303, commonRow1304, commonRow1305, commonRow1306, commonRow1307, commonRow1308, commonRow1309, commonRow1310, commonRow1311, commonRow1312, commonRow1313, commonRow1314, commonRow1315, commonRow1316, commonRow1317, commonRow1318, commonRow1319, commonRow1320, commonRow1321, commonRow1322, commonRow510, commonRow1323, commonRow1324, commonRow1325, commonRow1326, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1327, commonRow1328, commonRow1329, commonRow1330]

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

end MartonPFR.Certificate.Branch21.R5
