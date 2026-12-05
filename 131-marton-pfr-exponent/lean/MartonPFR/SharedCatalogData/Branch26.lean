import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch26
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common61
import MartonPFR.ResolvedData.Common62

open Convexity

namespace MartonPFR.Certificate.Branch26.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,105,275,379,3,26,643,119,96,171,84,172,229,30,111,5,403,60,19,9,283,284,210,27,28,8,29,22,44,440,645,639,98,446,447,448,452,453,426,405,457,451,449,458,459,460,252,454,239,462,62,110,461,463,464,465,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,274,481,47,699,501,646,14,15,16,113,57,55,114,59,116,537,545,530,69,122,490,557,558,427,544,546,81,80,93,126,127,450,539,547,532,45,491,492,493,90,222,160,693,466,694,131,132,64,133,487,130,139,140,141,25,117,138,561,538,542,548,412,413,143,144,406,158,499,227,49,145,390,226,500,154,91,157,38,502,503,486,504,124,135,505,534,541,196,350,4,498,675,683,166,702,173,174,175,176,177,37,508,474,475,509,510,408,755,756,514,515,729,730,705,706,707,213,181,516,517,6,518,520,389,391,455,521,392,393,220,221,526,527,529,295,692,396,531,533,535,536,488,540,543,167,550,655,681,551,193,194,195,556,401,402,553,554,555,230,720,407,71,82,24,153,232,7,147,129,415,416,684,441,695,696,61,242,261,559,11,245,562,257,685,565,686,104,566,256,248,251,223,571,570,578,579,445,593,594,757,758,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], [(2,-336401829841866198591852324567693021251659493650306818084480510722046805969290729452893484279637680046357338026665137003009158593264349788072575604691735575080604477827235626251241305466898875020325737984527509658643466160545596888343333252257548987262357081193512657573297993466370250357368626004882599200341756873513183767688696509620123704125719867115975739784856026829747300944472359504633825633442209786187517340151923122263111862250429447184329807482276127919440521771356851028637329645531352691158277926682899313228741302386969373559643323953115906343476353397658787385735024297515543207962896835822696625693433554404801004399601029970366465173590442010052915643160672854560559323449248085715897232865643734676853378264529451000851756386), (1,-118189694500032214213022085771186785519549768641218519628249270611576569600748636876735053760222247430152355363523831163906156408483696518220372343664175784317366071124387721878235652324506119508320557257572720671657924229871680912011410935848153969190019328115104095470780769418682827772912948536842233190046945455046652324530803061361219670036780513136398274285685435338762645827385163556739007744116647966856168281035189241863466890542148798341818462283219227868486183493782889706868665120215483739949595467321545929060434175938153895425153466631509091397367956587821616466917320007337309176683515132962073606221877662860535765044678909064444031271522505058637853365095382816267919626010201579529201377855073754818534846411194512172293117144), (0,43730623272454584297147118875698616229331216788901137381994951059936506564188410569207401836366179481286566903494286875681615250107481295477888980057471382952376571140842531197516998506500867513157534057637009438447427656502491983388391198246844616332052970342984571265525843402902410562822704811204898151052700583030788005450316932553477019636364915114549463123556836066459392976126193553937538323818661079584265940773600053732178888530703836640790132312922385318927180216957669083855541941127817489308332168653455114952171289668381277072900700716657187148494266091960660194334982449943318091249067723287545485581512560882339434831838542665793708746981932226558302673792386067824653437192066390747133279106539364993457754559367547398643900000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow1126, commonRow4, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow9, commonRow376, commonRow10, commonRow377, commonRow378, commonRow14, commonRow379, commonRow15, commonRow630, commonRow381, commonRow18, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow398, commonRow1357, commonRow44, commonRow634, commonRow919, commonRow45, commonRow1454, commonRow545, commonRow546, commonRow46, commonRow636, commonRow47, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow63, commonRow64, commonRow922, commonRow66, commonRow68, commonRow69, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow638, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow1455, commonRow416, commonRow80, commonRow834, commonRow640, commonRow773, commonRow553, commonRow418, commonRow554, commonRow419, commonRow83, commonRow422, commonRow877, commonRow556, commonRow423, commonRow89, commonRow90, commonRow93, commonRow557, commonRow96, commonRow926, commonRow776, commonRow99, commonRow100, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow111, commonRow558, commonRow117, commonRow435, commonRow119, commonRow777, commonRow560, commonRow778, commonRow121, commonRow643, commonRow1456, commonRow972, commonRow1296, commonRow1136, commonRow443, commonRow444, commonRow779, commonRow135, commonRow1297, commonRow565, commonRow708, commonRow448, commonRow647, commonRow838, commonRow649, commonRow451, commonRow150, commonRow152, commonRow712, commonRow975, commonRow154, commonRow155, commonRow713, commonRow156, commonRow158, commonRow160, commonRow884, commonRow652, commonRow786, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow175, commonRow176, commonRow573, commonRow656, commonRow183, commonRow720, commonRow575, commonRow657, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow192, commonRow196, commonRow197, commonRow198, commonRow577, commonRow840, commonRow464, commonRow787, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow790, commonRow660, commonRow580, commonRow581, commonRow582, commonRow583, commonRow209, commonRow211, commonRow215, commonRow661, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1457, commonRow1458, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1459, commonRow1460, commonRow1461, commonRow1462, commonRow1463, commonRow1464, commonRow1465, commonRow1466, commonRow1467, commonRow1468, commonRow1469, commonRow1470, commonRow1471, commonRow1472, commonRow1473, commonRow1474, commonRow1475, commonRow1476, commonRow1477, commonRow1478, commonRow1479, commonRow1480, commonRow1481, commonRow510, commonRow1482, commonRow1483, commonRow1484, commonRow1485, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1486, commonRow1487, commonRow1488, commonRow1489, commonRow1490, commonRow1491]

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

end MartonPFR.Certificate.Branch26.R5
