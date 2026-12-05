import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch15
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
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45

open Convexity

namespace MartonPFR.Certificate.Branch15.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,96,19,5,135,71,68,69,105,275,403,60,9,283,284,210,26,27,28,22,44,440,526,30,700,645,639,446,447,448,449,450,451,452,453,426,85,454,50,459,558,458,294,145,455,456,405,457,460,252,20,462,62,110,701,518,274,61,536,533,561,557,538,461,463,464,465,3,130,223,160,692,186,128,368,224,46,108,151,178,691,155,70,156,72,18,12,29,73,539,541,239,35,720,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,481,47,699,501,646,14,15,84,16,113,57,55,114,59,116,537,545,530,122,90,123,124,37,647,648,490,81,80,93,126,127,532,45,491,492,493,129,693,466,694,487,139,140,141,25,117,138,412,413,111,143,144,406,158,4,498,499,390,226,500,154,503,486,504,655,656,657,658,659,505,427,546,540,547,534,196,350,675,683,171,172,166,702,173,38,508,502,474,227,475,509,510,408,731,732,208,703,704,728,192,514,515,729,730,516,517,662,663,664,519,520,665,666,667,521,392,393,740,741,181,91,82,401,402,220,221,10,529,295,396,531,535,488,542,543,222,544,548,167,550,17,407,553,554,555,229,551,230,6,24,153,232,708,104,709,556,415,416,684,441,11,695,696,685,240,697,698,242,261,559,245,562,257,136,565,686,566,149,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-481149090112557624830108938548175291344980135685487052131069728943718448434870100874807789128812154527147526463109181398839546190227420522961914774891583509267054961386791039276825460585971812185698323930068525923046571085263211428227133898965744704466759522356295814175437879845575048815377456768648100510052329592552407987847358228637368877352914067969853776839113262776275292560922309873742041795513738713913503927043442351820913222136450767750594638917267718712528556684571730223057194854409057781053485556611026750755696104920643049516041343459137387469924494004512164366767016100718956184962590911255299790177134328112130068159685265470984444580715485718583820741932008828267981999951640207814818629663767780914416334741958843434278), (1,-80881878687408304725375774547097557532633500862963637973192304350118938897645309704694632200913888447117573257923419298469613361191322590039724641081884465762114683561430365085323268996122401613677284141519493487283601877328302678939381178573059776288150043162151438825282810050872148714639612310356446496010395718772337020700973129117263340926264117900048581990964998924065136007162672411037757247249075964226905637094670064315164886199256564035541923288996486991872754854948524359839819632580118235055489897788849481699858534043669087641868517323636493500608402825063089873782862207672962676018588193545537690719869011347670783706090065380533704130325459326193708515939851530335761814897005948509640706463681767846727051846675920221373), (0,43750381420677929173137398184965882593262933039773535380777523777666118598337681879294291923480587483371573963670832120760173535617468995909470082301400836684102172808019906839861621664552694925750731631080783791148059111277861005174930229458525362217567041332752779644326131000616396631502113989535988835375558676755257003254062445183513086492890311566205555200384298875180579800863910676707031725553959020770684868851878688648434222466652081729259166073968535525687383522660920383303161841244014369268109197543586571743007550686424328742633805563172014167223515791283229209963701082126165858304002656723673163625200335298061722930729300457938076618020762459977291264725791177103521107671750163091851038901365148419723163965456634847500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow4, commonRow368, commonRow918, commonRow370, commonRow8, commonRow538, commonRow372, commonRow629, commonRow9, commonRow10, commonRow11, commonRow377, commonRow12, commonRow697, commonRow13, commonRow378, commonRow15, commonRow16, commonRow540, commonRow381, commonRow18, commonRow631, commonRow1047, commonRow827, commonRow19, commonRow968, commonRow633, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow829, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow396, commonRow41, commonRow398, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow57, commonRow58, commonRow60, commonRow62, commonRow63, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow405, commonRow70, commonRow550, commonRow71, commonRow638, commonRow73, commonRow1050, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow876, commonRow639, commonRow416, commonRow417, commonRow833, commonRow80, commonRow834, commonRow82, commonRow418, commonRow555, commonRow85, commonRow421, commonRow422, commonRow87, commonRow556, commonRow423, commonRow89, commonRow1051, commonRow90, commonRow424, commonRow641, commonRow91, commonRow93, commonRow1052, commonRow96, commonRow926, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow121, commonRow1053, commonRow1054, commonRow123, commonRow644, commonRow882, commonRow443, commonRow444, commonRow131, commonRow133, commonRow1055, commonRow646, commonRow137, commonRow708, commonRow1056, commonRow448, commonRow709, commonRow1057, commonRow648, commonRow838, commonRow1058, commonRow149, commonRow451, commonRow150, commonRow152, commonRow975, commonRow154, commonRow155, commonRow784, commonRow651, commonRow1059, commonRow839, commonRow653, commonRow164, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow176, commonRow719, commonRow573, commonRow656, commonRow180, commonRow720, commonRow574, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow1060, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow199, commonRow578, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow579, commonRow659, commonRow790, commonRow580, commonRow722, commonRow582, commonRow208, commonRow209, commonRow211, commonRow584, commonRow213, commonRow215, commonRow1061, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow1062, commonRow1063, commonRow1064, commonRow1065, commonRow1066, commonRow1067, commonRow1068, commonRow1069, commonRow1070, commonRow1071, commonRow1072, commonRow1073, commonRow1074, commonRow1075, commonRow1076, commonRow1077, commonRow1078, commonRow1079, commonRow1080, commonRow1081, commonRow1082, commonRow1083, commonRow1084, commonRow510, commonRow1085, commonRow1086, commonRow1087, commonRow1088, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1090, commonRow1091, commonRow1092, commonRow1093, commonRow1094]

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

end MartonPFR.Certificate.Branch15.R5
