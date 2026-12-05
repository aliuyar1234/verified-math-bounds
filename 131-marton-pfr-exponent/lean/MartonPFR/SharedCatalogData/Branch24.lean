import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch24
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
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common57
import MartonPFR.ResolvedData.Common58
import MartonPFR.ResolvedData.Common59

open Convexity

namespace MartonPFR.Certificate.Branch24.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,17,12,18,142,50,85,5,6,726,727,643,119,96,139,171,172,229,30,111,105,275,403,60,19,9,283,284,210,26,27,28,8,29,182,645,22,639,98,446,447,448,452,453,426,294,145,455,456,405,457,451,449,460,252,20,450,454,239,462,62,110,461,463,464,465,130,295,186,128,368,224,46,108,151,178,691,155,68,70,3,156,72,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,66,103,100,274,481,699,38,646,502,47,501,14,15,84,16,113,57,55,114,59,116,537,545,530,69,122,466,486,488,90,37,647,648,490,557,558,427,544,546,81,80,93,126,127,539,547,532,45,491,492,493,129,693,694,140,141,497,223,25,117,138,561,538,458,542,548,412,413,143,144,487,499,135,390,226,500,160,154,91,157,503,504,655,656,657,658,659,505,534,541,196,350,4,498,675,683,166,173,508,474,227,475,509,510,408,61,728,192,514,515,729,730,516,517,181,518,520,553,554,665,666,667,521,392,393,82,220,221,529,692,396,531,533,535,536,540,543,222,167,550,681,386,387,7,230,401,402,379,24,165,551,407,71,682,556,153,232,555,415,416,684,441,695,696,459,242,261,559,11,245,562,257,685,565,686,566,256,149,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-85255675257550775980976530990054837563068678263328920855554549139646616939808876709153948878506787574194090345535924222255417331138473718536910396102408212106817757443138932780766841084688229373510735114198093585516859788166821418117265826402019871414107049730249924164650304536634564402045310208101360747013478711792152742380810687498911401157120653877818308550966973906334553022231431751413083518549682249485691237746186440373876971164942507101389053189875972921385061356571851146180715210361574524691017016317436313920391885437143386685781978463937251824805368177552374997279583689661871708030222596759559191909698339690531085806936570994415649704563398050696705358059557145125887351310993202182157091915920968094710800743257161903396508), (1,-26342214425931097104932964128758283148049858962296997449699008061640284664001295207826982341555011932011573180537512668107887286455918642428337520229062698920412101724572339535570855598298727422710349624080521442951981025388828207098676451294386310701748245827860142359304197549117704340028208430881035528084330011551662840526702092833123287854406845248616631858923204218070324244243418963613858034305308137220145858096356856011166800052185148171454239986176359615552820962221715389332050863254214424997374128873775388078960115361407553896725641169954265378691426130159451846984408634665363450526748018497604474117468600648926988409268843613729482771646835105026370703425554078907925084391598348552809629886399252448057202212728581639817538), (0,10521551909612437194901743199477985795797088899463388771230274124452879725189886504713471429260969232295954411530746122330439382713165569996061542162886188132491382138903208929584735711467617540526592521988996754811465864152587270118646613820666651887361885252585247130552931360900441283093315995704492257644041213699364060090725566980402666039634833209551064496332869492843789996630433843937874030104225356246360480563190914568084647058808144378374907134300351076849331334821884737654789273054945146604502685863571423744102645106844848142650559055064544389072770174039292126457220227282221098959430868345656887462860157449357603566242954325564771923401916709190681917179938981110583945704672087092882382308570110725030542932161730050815625)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow761, commonRow365, commonRow3, commonRow826, commonRow4, commonRow369, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow9, commonRow376, commonRow10, commonRow377, commonRow13, commonRow378, commonRow14, commonRow15, commonRow16, commonRow540, commonRow630, commonRow381, commonRow18, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow34, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow40, commonRow41, commonRow398, commonRow1357, commonRow44, commonRow634, commonRow919, commonRow45, commonRow635, commonRow545, commonRow47, commonRow48, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow54, commonRow58, commonRow1358, commonRow60, commonRow1392, commonRow62, commonRow549, commonRow64, commonRow65, commonRow66, commonRow68, commonRow69, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow73, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow77, commonRow833, commonRow80, commonRow834, commonRow82, commonRow418, commonRow554, commonRow555, commonRow83, commonRow422, commonRow86, commonRow87, commonRow556, commonRow423, commonRow89, commonRow90, commonRow641, commonRow93, commonRow96, commonRow776, commonRow99, commonRow100, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow558, commonRow117, commonRow119, commonRow778, commonRow121, commonRow971, commonRow123, commonRow835, commonRow439, commonRow881, commonRow128, commonRow129, commonRow1296, commonRow1136, commonRow443, commonRow1260, commonRow1393, commonRow131, commonRow1394, commonRow136, commonRow137, commonRow138, commonRow1297, commonRow708, commonRow143, commonRow144, commonRow145, commonRow566, commonRow929, commonRow838, commonRow451, commonRow151, commonRow152, commonRow712, commonRow155, commonRow784, commonRow839, commonRow164, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow176, commonRow573, commonRow656, commonRow180, commonRow183, commonRow575, commonRow1013, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow577, commonRow464, commonRow788, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow660, commonRow580, commonRow581, commonRow582, commonRow583, commonRow208, commonRow209, commonRow211, commonRow213, commonRow1395, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1396, commonRow1397, commonRow1398, commonRow1399, commonRow1400, commonRow1401, commonRow1402, commonRow1403, commonRow1404, commonRow1405, commonRow1406, commonRow1407, commonRow1408, commonRow1409, commonRow1410, commonRow1411, commonRow1412, commonRow1413, commonRow1414, commonRow1415, commonRow1416, commonRow1417, commonRow1418, commonRow510, commonRow1419, commonRow1420, commonRow1421, commonRow1422, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1388, commonRow1423, commonRow1424, commonRow1425, commonRow1426]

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

end MartonPFR.Certificate.Branch24.R5
