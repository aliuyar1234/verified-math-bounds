import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch50
import MartonPFR.CommonCatalogData.Library
import MartonPFR.SharedCatalogData.Library
import MartonPFR.ResolvedData.Special0
import MartonPFR.ResolvedData.Special1
import MartonPFR.ResolvedData.Special2
import MartonPFR.ResolvedData.Special3
import MartonPFR.ResolvedData.Special4
import MartonPFR.ResolvedData.Special5
import MartonPFR.ResolvedData.Special6
import MartonPFR.ResolvedData.Special7
import MartonPFR.ResolvedData.Special8
import MartonPFR.ResolvedData.Special9
import MartonPFR.ResolvedData.Special10
import MartonPFR.ResolvedData.Special11
import MartonPFR.ResolvedData.Special12
import MartonPFR.ResolvedData.Special13
import MartonPFR.ResolvedData.Special14
import MartonPFR.ResolvedData.Special15
import MartonPFR.ResolvedData.Special16
import MartonPFR.ResolvedData.Special17
import MartonPFR.ResolvedData.Special18
import MartonPFR.ResolvedData.Special19
import MartonPFR.ResolvedData.Special21
import MartonPFR.ResolvedData.Special22
import MartonPFR.ResolvedData.Special23
import MartonPFR.ResolvedData.Special24
import MartonPFR.ResolvedData.Special25
import MartonPFR.ResolvedData.Special26
import MartonPFR.ResolvedData.Special27
import MartonPFR.ResolvedData.Special29
import MartonPFR.ResolvedData.Special30
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special36
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90

open Convexity

namespace MartonPFR.Certificate.Klbranch50.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,275,520,519,427,102,104,44,528,527,526,22,19,190,142,50,85,784,239,98,5,135,229,30,111,105,403,60,24,15,25,9,283,284,210,27,28,8,182,139,171,440,645,639,446,447,448,452,453,426,405,457,451,449,458,459,460,252,462,62,110,461,463,464,465,294,130,295,655,3,11,675,114,753,683,186,368,455,692,46,108,151,178,691,155,68,70,156,72,18,12,29,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,274,481,14,84,16,113,57,55,59,116,69,122,90,123,124,81,80,93,126,127,45,491,492,493,693,466,694,656,754,487,140,141,117,138,412,413,787,406,158,246,247,650,651,4,498,454,702,129,145,390,226,500,224,490,56,152,153,154,47,38,501,502,503,486,504,657,658,659,474,674,143,505,499,223,20,196,350,172,166,173,227,475,241,713,509,510,408,860,861,518,514,515,165,799,97,800,389,391,665,666,667,82,401,402,220,221,529,530,396,531,532,533,534,535,536,537,488,538,539,540,541,542,543,222,544,545,546,547,816,548,167,550,133,378,17,193,194,195,91,556,96,436,553,554,555,7,551,415,416,119,230,6,232,392,684,557,558,441,695,696,240,559,61,685,697,698,37,242,261,245,562,257,565,686,566,248,561,699,149,251,687,160,572,573,574,575,568,580,581,582,782,632,631,583,584,585,586,587,588,589,590,591,592,450,571,570,578,579,445,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,2], [(2,-363986324044005549169252935772001196427687914243398502193868322348775121174607116556948584535635320762400805306685922263695573939427787060748584376121485997202827994258408361052196411434001893221453887493900419813667761124019981972569389854807120166418263089669662725559148450944817960154281454529262856974146562964395656524323451222385063429292824938855466768245929580862722416150969892962529305402948218315411064486642476146609048290177605623709334934677356836652905662262272657203784523363032017358506415158237423596120741034503706378247457797435927644852705271683391217751841504333507577173825404902530383420196791668419362869090211906434692226369902664667511142847758486612117864880182610), (1,-28035841534365301773724391979353103606072707797023882742137623234949894315079630163019286894487654959061314649539507653032225786094469269433922030439698197452043117510023319419400120357796200982474542098678070369961915033102228440746443665099912496082406670906458407650388429593809789844334341669338802402000641010738178777685793011658013001304315280008275350123447992505819240861943629802864075087561367284048995108816933424006619364220580363306809813725957406386088309260720419859781007884634174366368030619492659261019150710327463168735775210111389242071009432366487004551246324521329394167203586093177214667021359267858659611980338218317829642201418516144585270706001898696627440483191006), (0,19866706422862644311720358698530798137740248796183398851740303655400201335822731772249726825913604445006709347747351636582809628317157036205556548047041174393281152752353950065702437139951106280265813750167815116133898430013031798287485722066370653882585560196153675953804060798869512973318548823099745413635120771455555047457184271533309379514897499358416664984971890745825674350174210541615240049056627319767161118525820179747348850817033293869389245471024678664027838349384545286919022595533116205153474013092511070629393472332371867488830073550705021480610524441008176089998164406614729241417958297732370258363834446316720312803176031262542488626542107240390804311788849320124038981361500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2007, specialRow835, specialRow633, specialRow3, specialRow352, specialRow4, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow1237, specialRow356, specialRow357, specialRow13, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow21, specialRow22, specialRow23, specialRow24, specialRow767, specialRow768, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow44, specialRow640, specialRow46, specialRow47, specialRow49, specialRow371, specialRow52, specialRow535, specialRow770, specialRow771, specialRow56, specialRow1533, specialRow373, specialRow59, specialRow375, specialRow1153, specialRow2093, specialRow376, specialRow61, specialRow377, specialRow948, specialRow63, specialRow845, specialRow2132, specialRow1419, specialRow67, specialRow380, specialRow68, specialRow381, specialRow382, specialRow69, specialRow541, specialRow72, specialRow384, specialRow1351, specialRow386, specialRow713, specialRow544, specialRow75, specialRow2028, specialRow387, specialRow644, specialRow1420, specialRow76, specialRow2031, specialRow2096, specialRow81, specialRow82, specialRow951, specialRow717, specialRow548, specialRow391, specialRow774, specialRow392, specialRow1116, specialRow89, specialRow395, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow108, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow399, specialRow401, specialRow556, specialRow2039, specialRow778, specialRow125, specialRow1045, specialRow2133, specialRow1082, specialRow403, specialRow406, specialRow2134, specialRow410, specialRow133, specialRow2098, specialRow783, specialRow2135, specialRow414, specialRow1118, specialRow2136, specialRow902, specialRow146, specialRow417, specialRow418, specialRow419, specialRow788, specialRow1157, specialRow1833, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow2137, specialRow1425, specialRow429, specialRow574, specialRow163, specialRow434, specialRow2138, specialRow435, specialRow165, specialRow436, specialRow1426, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow441, specialRow442, specialRow446, specialRow794, specialRow663, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow177, specialRow180, specialRow452, specialRow181, specialRow581, specialRow726, specialRow187, specialRow727, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow582, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow196, specialRow197, specialRow465, specialRow466, specialRow198, specialRow201, specialRow1005, specialRow204, specialRow206, specialRow207, specialRow208, specialRow209, specialRow210, specialRow854, specialRow212, specialRow214, specialRow215, specialRow216, specialRow217, specialRow467, specialRow219, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow221, specialRow222, specialRow223, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow800, specialRow801, specialRow593, specialRow2139, specialRow2140, specialRow2141, specialRow860, specialRow2142, specialRow2143, specialRow2144, specialRow2145, specialRow2146, specialRow2147, specialRow2148, specialRow2149, specialRow2150, specialRow2151, specialRow2152, specialRow2153, specialRow2154, specialRow2155, specialRow2156, specialRow2157, specialRow2158, specialRow2159, specialRow2160, specialRow2075, specialRow2161, specialRow2162, specialRow2163, specialRow2164, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow318, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow515, specialRow333, specialRow517, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow625, specialRow759, specialRow884, specialRow831, specialRow2165, specialRow886, specialRow834]

theorem innerChecked : inner.sharedCheck rows columns.size (resolvedTerms signedData) := by
  apply inner.checkedResolved
  decide +kernel

theorem innerAssembled {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (val : OrdinaryValues (homogeneous w F) τ meanings x) (shared : SharedValues w F τ sharedMeanings x)
    (cl : ClusterValues w F τ sharedMeanings x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ specialContext.diagonal.value specialContext.general.value specialContext.points) : sparseValue inner.target x≤0 :=
  inner.withResolved rowsChecked rowsSize nonpositive signedData innerChecked w F sym τ ha val shared cl obj h

end MartonPFR.Certificate.Klbranch50.R5
