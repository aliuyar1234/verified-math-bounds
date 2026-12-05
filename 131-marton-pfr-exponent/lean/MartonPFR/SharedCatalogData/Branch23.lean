import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch23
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
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common55
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common57

open Convexity

namespace MartonPFR.Certificate.Branch23.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,142,50,85,643,119,96,229,30,111,5,105,275,403,60,19,9,283,284,210,27,28,29,18,182,139,171,526,44,700,645,22,639,98,446,447,448,452,453,426,459,558,458,405,457,460,252,462,62,110,701,518,561,557,536,538,461,463,464,465,3,130,223,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,12,73,451,539,534,450,541,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,102,66,103,274,481,699,38,646,502,47,501,14,15,84,16,113,57,55,114,59,116,239,719,720,537,545,530,69,122,466,486,488,90,37,647,648,490,427,544,546,81,80,93,126,127,449,547,532,45,491,492,493,129,693,694,131,132,64,133,140,141,25,117,138,412,413,143,144,227,49,135,145,390,226,500,154,91,157,503,504,655,656,657,658,659,505,196,350,4,498,675,683,172,166,173,174,175,176,177,508,474,475,509,510,123,514,515,705,706,707,516,517,6,181,553,554,392,393,82,723,724,725,401,402,220,221,642,529,295,499,692,396,531,533,535,540,542,543,222,487,548,167,550,681,551,408,193,194,195,556,386,387,24,165,230,17,244,679,680,147,71,682,153,246,650,232,708,104,709,555,415,416,454,684,441,695,696,61,242,261,559,11,245,562,257,685,565,686,566,256,149,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1], [(2,-216387479500398692876407385702158459179837085287359490987971417881508450506312513346286645358015887499024352145069184587066711062887530307368541622991874237333163557855649693959691598888525448993838641517077561892871457427400564342427776150814953142122553013566524217299300297532998357174527475563317458440554276608630406894746352547522522573548215876615376715530302192796286126193692595781680451556198200660424290334984441012891859772975937963307569314952910178047419625460635485342699769149835451621661362826217645592737807489957030009919461644873208160875917877933880082722968065766833137061891175197013881525741483620589330631415468979659700714274893773130090312204784603933273519024156238549213753384610106707983664792163675732727042753334), (1,-63012109720425421096683963963982519043269159859126773937417748165317823717883635343309699710040921839769181841284009817781858288403237730685180639376344809240381435150479795489624152667267860647175804516177704524924496361632764005105692862417306260894220243533033093960629452664005976009843736419286635697216753649956645879594794448611893124523300959729260469859598960571897336514503015466870410040044822210489215512007830873698062253477770677294144783678779956124542826413082451254574618858731591470422653363384577105326675901417371359746204662835512777903719400139491369760778220659861016331310953095096181966685676452468559512720831799870298211983690342725048194414002268660614959607337869045117596294560482847815351129501746642555943421099), (0,26021661061023960896391009981952751856004190659008127755908621473294314338416918035937191067960221855531876426393249423428352423889015971797146617873435140216936920980390227922153524812436101193903332859407645392472916908050485508299538825031041422985044677387876375872627813663179249054711057960296671450374811852420909207638266622801467265777938239686410404598393849967892474276585987571146634876190470796983654139745940072795286620823066105707763228922302223336307876317900835234953425602210342501950783307448616684271108419150929390134805921022677568596716024832524020520369082546877583981864592775793483683503292812530379729228287009082776251346755503374648863667500046040553197519346360432817048816576135684095495114912137299326921850000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow3, commonRow4, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow629, commonRow9, commonRow376, commonRow10, commonRow377, commonRow697, commonRow378, commonRow379, commonRow15, commonRow381, commonRow18, commonRow631, commonRow827, commonRow19, commonRow968, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1008, commonRow1048, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow33, commonRow34, commonRow35, commonRow37, commonRow543, commonRow764, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow40, commonRow41, commonRow398, commonRow1357, commonRow44, commonRow634, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow47, commonRow49, commonRow53, commonRow54, commonRow769, commonRow1358, commonRow60, commonRow62, commonRow549, commonRow64, commonRow65, commonRow66, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow551, commonRow77, commonRow416, commonRow417, commonRow80, commonRow82, commonRow640, commonRow773, commonRow418, commonRow554, commonRow83, commonRow86, commonRow556, commonRow89, commonRow90, commonRow641, commonRow775, commonRow91, commonRow93, commonRow95, commonRow96, commonRow926, commonRow98, commonRow776, commonRow99, commonRow100, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow430, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow778, commonRow121, commonRow643, commonRow123, commonRow1219, commonRow561, commonRow126, commonRow972, commonRow439, commonRow1296, commonRow443, commonRow1260, commonRow779, commonRow1359, commonRow445, commonRow131, commonRow132, commonRow563, commonRow138, commonRow139, commonRow140, commonRow565, commonRow708, commonRow143, commonRow566, commonRow929, commonRow148, commonRow711, commonRow151, commonRow1331, commonRow152, commonRow712, commonRow650, commonRow154, commonRow155, commonRow156, commonRow568, commonRow651, commonRow785, commonRow652, commonRow653, commonRow164, commonRow786, commonRow654, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow572, commonRow176, commonRow573, commonRow656, commonRow183, commonRow720, commonRow657, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow577, commonRow464, commonRow788, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow580, commonRow581, commonRow582, commonRow583, commonRow208, commonRow209, commonRow791, commonRow211, commonRow584, commonRow213, commonRow723, commonRow724, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1360, commonRow1361, commonRow1362, commonRow1363, commonRow1364, commonRow1365, commonRow1366, commonRow1367, commonRow1368, commonRow1369, commonRow1370, commonRow1371, commonRow1372, commonRow1373, commonRow1374, commonRow1375, commonRow1376, commonRow1377, commonRow1378, commonRow1379, commonRow1380, commonRow1381, commonRow1382, commonRow510, commonRow1383, commonRow1384, commonRow1385, commonRow1386, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1387, commonRow1388, commonRow1389, commonRow1390, commonRow1391]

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

end MartonPFR.Certificate.Branch23.R5
