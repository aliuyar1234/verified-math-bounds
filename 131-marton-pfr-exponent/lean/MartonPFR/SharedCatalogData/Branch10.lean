import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch10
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
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common36

open Convexity

namespace MartonPFR.Certificate.Branch10.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,17,12,18,142,50,85,5,6,726,727,229,30,111,105,275,403,60,19,9,283,284,210,27,28,29,645,22,639,119,96,98,446,447,448,454,294,145,455,456,405,457,458,459,453,460,252,20,450,426,449,452,561,557,536,538,461,463,464,465,130,295,186,128,368,3,396,135,692,46,108,151,178,691,155,68,70,156,72,73,239,35,720,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,62,4,535,462,101,66,103,274,61,533,498,110,490,14,15,84,16,113,57,55,114,59,116,719,537,545,69,122,427,540,481,90,37,47,647,648,81,80,93,126,127,45,491,492,493,693,466,694,487,497,160,139,140,141,223,25,117,138,412,413,143,144,546,224,406,129,158,390,226,500,154,91,157,38,501,502,503,486,504,655,656,657,658,659,505,547,534,541,196,350,171,172,166,173,508,474,227,475,509,510,407,408,682,703,704,728,192,514,515,729,730,705,706,707,516,517,181,518,553,554,392,393,82,723,724,725,401,402,220,221,529,530,499,531,532,488,539,542,543,222,544,548,167,550,675,551,230,100,386,387,451,556,24,153,232,683,555,415,416,684,558,441,695,696,685,240,697,698,242,261,559,11,245,562,257,136,565,686,566,149,248,699,251,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-48114787470068323067045641366293969403867504829941970798188361423884019754253752854797158686113306355921145496526973263011860572762142046739349244446859726744709035143183815885254722647674197444285335077301307144416820342203493401971062796870685220772799604157742968356848538080190548870179854767269170688442779659618227785373076585210723200929117885689637941828340043956135916686013904232346222635137701645118621218861598136277128285650618707996512681365332517957128381015184571155923923774322093670873287212301394533577177870161300274341003364835063466984947223009974750378097832064720886709186732036434905455199583090182596010641741943743528641350226993989859893029889631562007930581641264142915727575826762912701721924225836701381910519311570349576), (1,-3848901559602162222652024090066667090326245419549708864838247658300263650063736872615512440319479499825461741334614592063137011244074277830666098669955237320822542440281558984312076330008982504152358795059480691140333084785618577076039233865076706026571911010863723678692990526635150835210648921673789298708767276208888522027254162018760108637042226208861035870825016564164037921652159671972803628550006842646502900564649507697234675873443781961095491486266430900050073749512135670846702992397515263029053940922565977399319430313046871970334833338057063625009585213782726921440287122134723575997465752739368729230990156961960418240491655091595296131862173552679099379452349382308104815734380697482795180844133305047126527255597916078953595567837980503), (0,2691708664071005653111029654914668539458746468017151988980447526103821109099974179872295323712251675709476085225093681121625779248936434687187720154817409528828126614033475731169596873961134196565592072477004637526991358141803475647023299905769668086690854721802897266174404473357360810165375561066712871395032473931138579256500581919448446496509817936242386012364526174331495527700992854032517568408652498764051716861321927127029722502704194186097124727965308162561021235090057741910064099565402792083405885692034085843007089827035066974229321140230392753609211592311899004903615483388611187314580632543077588359631871676276318644269461040103120109044812336322310881887152361106477110498831135754424715522412559927845161931907436824344495422741906875)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow760, commonRow761, commonRow365, commonRow3, commonRow826, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow9, commonRow376, commonRow10, commonRow12, commonRow13, commonRow378, commonRow379, commonRow15, commonRow16, commonRow540, commonRow762, commonRow827, commonRow19, commonRow20, commonRow21, commonRow22, commonRow828, commonRow541, commonRow385, commonRow26, commonRow829, commonRow28, commonRow542, commonRow29, commonRow390, commonRow30, commonRow31, commonRow763, commonRow830, commonRow36, commonRow37, commonRow543, commonRow764, commonRow765, commonRow38, commonRow39, commonRow831, commonRow41, commonRow44, commonRow45, commonRow545, commonRow636, commonRow637, commonRow47, commonRow48, commonRow49, commonRow53, commonRow54, commonRow768, commonRow832, commonRow547, commonRow548, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow771, commonRow71, commonRow73, commonRow408, commonRow74, commonRow409, commonRow701, commonRow702, commonRow76, commonRow412, commonRow551, commonRow413, commonRow77, commonRow552, commonRow639, commonRow416, commonRow833, commonRow80, commonRow834, commonRow82, commonRow640, commonRow418, commonRow554, commonRow83, commonRow422, commonRow86, commonRow556, commonRow89, commonRow90, commonRow424, commonRow641, commonRow775, commonRow91, commonRow93, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow560, commonRow121, commonRow643, commonRow835, commonRow644, commonRow128, commonRow836, commonRow443, commonRow445, commonRow131, commonRow646, commonRow837, commonRow144, commonRow566, commonRow780, commonRow781, commonRow838, commonRow148, commonRow150, commonRow152, commonRow154, commonRow155, commonRow784, commonRow785, commonRow839, commonRow164, commonRow166, commonRow456, commonRow167, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow183, commonRow574, commonRow575, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow189, commonRow191, commonRow194, commonRow658, commonRow196, commonRow197, commonRow198, commonRow577, commonRow578, commonRow840, commonRow203, commonRow204, commonRow205, commonRow206, commonRow579, commonRow659, commonRow580, commonRow581, commonRow582, commonRow583, commonRow208, commonRow209, commonRow211, commonRow584, commonRow212, commonRow213, commonRow215, commonRow217, commonRow218, commonRow725, commonRow219, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow842, commonRow843, commonRow844, commonRow845, commonRow846, commonRow847, commonRow848, commonRow849, commonRow850, commonRow851, commonRow852, commonRow853, commonRow854, commonRow855, commonRow856, commonRow857, commonRow858, commonRow859, commonRow860, commonRow861, commonRow862, commonRow863, commonRow864, commonRow510, commonRow865, commonRow866, commonRow867, commonRow868, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow869, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow870, commonRow871, commonRow872, commonRow825, commonRow873]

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

end MartonPFR.Certificate.Branch10.R5
