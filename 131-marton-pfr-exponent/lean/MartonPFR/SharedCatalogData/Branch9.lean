import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch9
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
import MartonPFR.ResolvedData.Common33
import MartonPFR.ResolvedData.Common34

open Convexity

namespace MartonPFR.Certificate.Branch9.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,17,12,18,142,50,85,19,5,135,229,30,111,105,275,403,60,9,283,284,210,27,28,29,3,437,438,439,22,440,645,639,119,96,98,446,447,448,454,294,145,455,456,405,457,460,252,20,453,458,452,461,463,464,465,130,295,186,128,368,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,62,4,535,462,101,66,103,274,61,533,498,481,699,38,646,502,47,501,490,14,15,84,16,113,57,55,114,59,116,239,719,720,537,545,69,122,466,486,488,90,37,647,648,81,80,93,126,127,45,491,492,493,693,694,131,132,64,133,487,427,546,110,139,140,141,25,117,138,450,449,561,557,547,538,412,413,143,144,224,406,158,499,227,49,390,226,500,154,503,504,124,505,540,426,534,541,223,196,350,675,683,171,172,166,173,174,175,176,177,508,474,475,509,510,386,387,514,515,705,706,707,516,517,6,181,721,722,519,518,521,392,393,91,82,723,724,725,401,402,220,221,529,530,692,396,531,532,536,539,542,543,222,544,548,167,550,655,681,551,408,553,554,555,230,451,24,153,232,556,459,129,246,650,415,416,684,441,11,695,696,685,240,697,698,242,261,559,245,562,257,136,558,565,686,566,149,248,251,160,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-386451766985530900580000740602854336430514588555795002787882221687423572640531729740389312232123684541642119079699920864371307462386770319083690206039234429089002175963875873338936870679861997005025696413179469708546180307166461552136292497971275908213684192509704157110025678256974876532934239533349944854521564093792714256830694868811866370797681325604201761674707160426155000176925751775966162263393739385515937612544164985581325468640529738613033419320812627878652904298720237996970960297171573822344074923815807576306335321884623645879461132152815142713730783335491579033918225264848035073070804401784312065356710765768369841714730433311238692650907147242301502684773890926440409761792524302495141331886009063884011281817398890), (1,-25216513630837760909221808978178867931151459195855346771079769460696198198567114330218346438620224935535656052176844815765030944788493725703792618596767784058377140958867110889252177429389976626846265741280198040264794420836753166876913244262534930514140561239002189422571797185332366509900038038121854451943959513495718855522954418603210704238632595544582327799412528533039517411087610383282595789383109042472217574996000746416086461747973380085569557367196150601157556894304224233778110714359280696553192176742267166940444767993095661066611464497813495142002578388569269617339377983149813583824684094096591713369368966372538994952529163770149695858486691555444088492298462838604344243012196345575421473548643769908384240789523634), (0,18576821576796974332893632181637686213530437684687559693103872488940207075684671403036265332623814606479126306192135441942619255231243581886535878199998914619223828717849059471874214208047000731299102316013082661697016473991972186050558750581962218361184903750562806600733152723459895271377150038581810793890441439422060946904831398235524130139177506568165751904754836900502335005540952924441962832606920403084225523023528288631087426616359577019535496454407420975507893627589379991278511189751091451941134463494284212698876828153713570592156768820867166761382241780171837776932219562525465653741468468982379596180948937064668753463547318850068205796505497688279388420105113664164898944905559804958143358524103322908033638101025000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow761, commonRow365, commonRow3, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow371, commonRow372, commonRow9, commonRow376, commonRow10, commonRow12, commonRow13, commonRow378, commonRow15, commonRow16, commonRow762, commonRow19, commonRow20, commonRow21, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow30, commonRow31, commonRow763, commonRow33, commonRow34, commonRow35, commonRow36, commonRow37, commonRow543, commonRow764, commonRow765, commonRow38, commonRow39, commonRow766, commonRow41, commonRow44, commonRow45, commonRow545, commonRow546, commonRow46, commonRow636, commonRow767, commonRow47, commonRow49, commonRow50, commonRow53, commonRow54, commonRow768, commonRow547, commonRow548, commonRow58, commonRow769, commonRow60, commonRow62, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow69, commonRow770, commonRow70, commonRow771, commonRow550, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow76, commonRow412, commonRow551, commonRow413, commonRow77, commonRow414, commonRow80, commonRow640, commonRow773, commonRow418, commonRow554, commonRow774, commonRow83, commonRow421, commonRow422, commonRow556, commonRow423, commonRow89, commonRow90, commonRow641, commonRow775, commonRow91, commonRow93, commonRow96, commonRow97, commonRow776, commonRow99, commonRow100, commonRow101, commonRow102, commonRow104, commonRow105, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow560, commonRow778, commonRow121, commonRow643, commonRow124, commonRow439, commonRow443, commonRow444, commonRow779, commonRow131, commonRow646, commonRow136, commonRow565, commonRow647, commonRow780, commonRow781, commonRow782, commonRow451, commonRow150, commonRow152, commonRow154, commonRow155, commonRow156, commonRow157, commonRow783, commonRow784, commonRow785, commonRow455, commonRow165, commonRow166, commonRow786, commonRow717, commonRow654, commonRow456, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow173, commonRow176, commonRow719, commonRow573, commonRow183, commonRow574, commonRow575, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow189, commonRow191, commonRow658, commonRow196, commonRow197, commonRow198, commonRow578, commonRow464, commonRow787, commonRow788, commonRow789, commonRow203, commonRow204, commonRow205, commonRow206, commonRow579, commonRow659, commonRow790, commonRow660, commonRow580, commonRow581, commonRow208, commonRow209, commonRow791, commonRow211, commonRow212, commonRow215, commonRow724, commonRow217, commonRow218, commonRow219, commonRow220, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow586, commonRow587, commonRow792, commonRow793, commonRow794, commonRow795, commonRow796, commonRow797, commonRow798, commonRow799, commonRow800, commonRow801, commonRow802, commonRow803, commonRow804, commonRow805, commonRow806, commonRow807, commonRow808, commonRow809, commonRow810, commonRow811, commonRow812, commonRow813, commonRow814, commonRow510, commonRow815, commonRow816, commonRow817, commonRow818, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow821, commonRow822, commonRow823, commonRow824, commonRow825]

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

end MartonPFR.Certificate.Branch9.R5
