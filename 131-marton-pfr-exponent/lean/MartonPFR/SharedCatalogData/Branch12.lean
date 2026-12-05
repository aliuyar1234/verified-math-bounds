import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch12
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
import MartonPFR.ResolvedData.Common39
import MartonPFR.ResolvedData.Common40

open Convexity

namespace MartonPFR.Certificate.Branch12.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,427,7,8,102,104,44,528,527,526,17,12,18,142,50,85,71,68,69,229,30,111,5,105,275,403,60,19,9,283,284,210,26,28,29,645,22,639,119,96,98,446,447,448,452,453,426,454,294,145,455,456,405,457,451,449,458,459,460,252,20,561,557,536,538,461,463,464,465,186,128,368,224,135,692,46,108,151,178,691,155,70,156,72,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,62,4,535,462,101,66,103,274,61,533,498,534,542,110,490,14,15,84,16,113,57,55,114,59,116,239,719,720,537,545,122,90,45,466,486,487,488,540,481,37,47,647,648,81,80,93,126,127,539,532,491,492,493,129,693,694,131,132,64,133,158,130,497,160,139,140,141,223,25,117,138,412,413,390,226,500,154,91,157,38,501,502,503,504,655,656,657,658,659,505,144,143,546,450,547,541,196,350,165,166,171,172,173,174,175,176,177,508,474,227,475,509,510,408,520,514,515,516,517,736,737,676,6,181,721,722,553,554,389,391,518,208,521,392,393,82,723,724,725,401,402,220,221,529,530,295,499,396,531,543,222,544,548,167,550,675,193,194,195,551,182,230,682,556,24,153,232,681,683,246,650,555,415,416,684,558,441,11,695,696,240,685,697,698,242,261,559,245,562,257,136,565,686,566,149,248,699,251,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-88881185989326719861797012962931690069321554927041133785391390810566136805478112865272837531181999129455262604664223673438336733271770183519806071958450571637252915245866056262144951172464670474168958009867543834694374846279480456945078477273108341761076130958626983836335725870668026790633476487352725951965077719193015966902853877953697334306579456558143850102627213943189540551992096055561357035247935170064406846855175870306466040791966594344483280270859723293744704949483896653738755185766062432412821590858447116192724680266420060282118596485936997589508093148819203766034539133789896736879882744444769176080454349935004694478406272003971183398562381924673405540075575446450678077719235080612639825353941092384999599458119252658576735353418666764), (1,-10332520420068694190883207809230638923274783927569541629001794717798523143554549066758033141811656488127301775273048258134017003640144429673447584443360559719927034895823902711708618158134032503437135056911537789943067385116680995018098627012481029499676572933290631320607756863959552761987794564892339458036556626459636349547245183124140328713909986239053849980906770520085861673746974967014902667380782402227225326616820183701139295096744701171426197029022035839227519597595647565515353484461679206044245134007349319215967029979558741433631079448576159131041919939161006134166498973114262649106842071355481968140394147876674576947109086438550771277621850920303763303232252915505915444369253011644821683640721088177094157282968902229858461224968941785), (0,6444253332169340325700499526106231176280625333348178733919807092610746067171304053604213535163368868485912312079811017603864099839131370978667205827233257433991580546523026336915780435223456730001765609669931633943644893288899880331708273998119713505786386981950039346304575998452527204676671292040149465647726404632593011511072448061384265720960434729859895401671109069160026454161659688513596143827009094255460100886098834384323979475737611522823187997058739768639772345246064444898317148675655280287032904883594625454557821451443907700972668114785527892066808101824544912994514858105363302970841510755480866697968529719868993272426795627523246028648998100020265803061787022225984565693808635003926567389391159572344843561574541831360188059310862500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow1, commonRow761, commonRow365, commonRow3, commonRow918, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow9, commonRow376, commonRow10, commonRow377, commonRow12, commonRow13, commonRow378, commonRow14, commonRow379, commonRow15, commonRow16, commonRow827, commonRow19, commonRow21, commonRow384, commonRow828, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow30, commonRow31, commonRow763, commonRow874, commonRow830, commonRow36, commonRow37, commonRow543, commonRow764, commonRow765, commonRow38, commonRow39, commonRow395, commonRow831, commonRow41, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow637, commonRow47, commonRow48, commonRow49, commonRow53, commonRow921, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow65, commonRow922, commonRow923, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow771, commonRow924, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow413, commonRow77, commonRow78, commonRow80, commonRow82, commonRow773, commonRow418, commonRow925, commonRow554, commonRow774, commonRow83, commonRow86, commonRow877, commonRow878, commonRow423, commonRow89, commonRow641, commonRow775, commonRow91, commonRow93, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow102, commonRow104, commonRow105, commonRow107, commonRow108, commonRow109, commonRow642, commonRow110, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow120, commonRow121, commonRow927, commonRow123, commonRow126, commonRow127, commonRow440, commonRow928, commonRow443, commonRow779, commonRow706, commonRow131, commonRow135, commonRow565, commonRow708, commonRow143, commonRow144, commonRow883, commonRow145, commonRow647, commonRow929, commonRow781, commonRow930, commonRow711, commonRow451, commonRow150, commonRow152, commonRow154, commonRow155, commonRow156, commonRow157, commonRow931, commonRow783, commonRow159, commonRow785, commonRow932, commonRow164, commonRow166, commonRow786, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow719, commonRow573, commonRow177, commonRow183, commonRow574, commonRow458, commonRow657, commonRow186, commonRow576, commonRow187, commonRow191, commonRow194, commonRow196, commonRow462, commonRow197, commonRow198, commonRow578, commonRow464, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow579, commonRow659, commonRow580, commonRow581, commonRow208, commonRow209, commonRow791, commonRow211, commonRow213, commonRow215, commonRow217, commonRow218, commonRow725, commonRow219, commonRow220, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow586, commonRow587, commonRow934, commonRow935, commonRow936, commonRow937, commonRow938, commonRow939, commonRow940, commonRow941, commonRow942, commonRow943, commonRow944, commonRow945, commonRow946, commonRow947, commonRow948, commonRow949, commonRow950, commonRow951, commonRow952, commonRow953, commonRow954, commonRow955, commonRow956, commonRow957, commonRow958, commonRow510, commonRow959, commonRow960, commonRow961, commonRow962, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow869, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow963, commonRow964, commonRow965, commonRow966]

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

end MartonPFR.Certificate.Branch12.R5
