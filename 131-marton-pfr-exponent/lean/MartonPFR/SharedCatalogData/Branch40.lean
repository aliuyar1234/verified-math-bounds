import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch40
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common75
import MartonPFR.ResolvedData.Common76

open Convexity

namespace MartonPFR.Certificate.Branch40.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,102,104,44,528,527,526,142,50,85,643,119,96,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,28,8,29,18,22,440,645,639,98,449,450,451,459,558,458,405,457,447,453,460,448,252,446,426,452,62,110,462,537,536,461,463,464,465,455,160,692,186,368,224,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,66,103,100,274,481,4,498,490,14,15,84,16,113,57,55,114,59,116,545,530,69,122,90,37,47,647,648,81,80,93,126,127,45,491,492,493,129,693,466,694,132,158,487,130,427,546,535,139,140,141,25,117,138,412,413,143,144,227,49,145,390,226,500,154,91,157,38,501,502,503,486,504,505,20,196,350,675,683,171,172,166,454,742,743,173,508,474,475,509,510,408,386,387,520,514,515,516,517,665,666,667,521,392,393,401,402,220,221,529,295,499,396,531,532,488,538,540,541,542,543,222,544,547,548,167,550,655,571,7,230,61,533,553,554,555,539,551,71,682,556,24,17,153,232,82,518,534,246,181,650,415,416,239,684,557,441,695,696,242,261,559,561,254,562,257,685,563,565,686,566,248,699,251,570,578,579,593,594,767,768,769,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-4775607233055589299811481632473846052538794745411533365286690966277631900738938280247581043153801871485754357531266498243022862223022121442932759208243825989240826021479229359176036760569028393225489682297570535096951076833814059420592601886441903718655891290130243519312135977125335650822343539762200901020645648108387747229406044117527954219965603806320771455996871069787203560232467890775751340721460108790026603056978643860595846965774292245521204790982955377024537695484655106587222478073772420307985709084112190683369750103451103540412315582303548902723813156658674473965111381703469544235405396060137008971373082485346056974122703981098066738319000448068376953680601652604645574864722959322148275872205362687183457310), (1,-4222173202469635419870476157681996695968058783242403818004512906126209500553242101924599849517382433632480608691215123088280565598569427305735032786886554201545325832285042463646879158634591147000535140926272994206587921678534928726911715322165596596713748367170961278351025983125113881505707729551117600689518484234566915050054855664694211284254218077419101867149035254925008713699957289981897235128145335036209055808721494631976953865932452125116962652095012968135082830722425003142000672451713756120466222024425008170184316972756632369030115138295372020111071340150960930698859519266092250542688017526140508524839638358009120035701089578222774051228899142943105654838730989855841119922095372838332559404629452963213173627), (0,811187379235801425101502420377674088829804457910045295560308985382148130976956190240296590025033834929962185107797088805952615796901831228528011565876947791996054741982245248793184814812690618622777421024111125999076284121927652450030792351378793400491930141083773217108625131222282365671774774058243451018517743130151724960099231409602942908262653937574938236146437710163149707564868632504648180120037705707511589982152638810149462541047624573221378664741364101111723823411607263735109699060145564814356742688503546672963235051019172163338235885961818485139273922277038928136285557823943402109137803185796014263781178959875053716195254759946438022832171709914952820091363824617130487878958070991372874182628046746167655000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow761, commonRow3, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow1180, commonRow9, commonRow376, commonRow11, commonRow697, commonRow378, commonRow14, commonRow379, commonRow15, commonRow17, commonRow540, commonRow762, commonRow1784, commonRow18, commonRow1781, commonRow19, commonRow633, commonRow1817, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow36, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow41, commonRow44, commonRow45, commonRow635, commonRow545, commonRow546, commonRow920, commonRow636, commonRow1785, commonRow47, commonRow49, commonRow53, commonRow54, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow1095, commonRow73, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow413, commonRow77, commonRow414, commonRow78, commonRow416, commonRow80, commonRow418, commonRow555, commonRow83, commonRow87, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow95, commonRow96, commonRow926, commonRow98, commonRow99, commonRow100, commonRow101, commonRow105, commonRow106, commonRow429, commonRow430, commonRow431, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow1527, commonRow121, commonRow561, commonRow439, commonRow128, commonRow129, commonRow1818, commonRow1296, commonRow443, commonRow444, commonRow1819, commonRow131, commonRow646, commonRow137, commonRow138, commonRow708, commonRow143, commonRow144, commonRow450, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow160, commonRow568, commonRow165, commonRow1096, commonRow654, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow572, commonRow176, commonRow573, commonRow183, commonRow720, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow200, commonRow1142, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow581, commonRow582, commonRow209, commonRow211, commonRow584, commonRow215, commonRow724, commonRow480, commonRow725, commonRow220, commonRow1749, commonRow222, commonRow223, commonRow225, commonRow1787, commonRow1820, commonRow726, commonRow1821, commonRow1822, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1823, commonRow1789, commonRow1790, commonRow1824, commonRow1792, commonRow1793, commonRow1794, commonRow1795, commonRow1796, commonRow1797, commonRow1798, commonRow1825, commonRow1800, commonRow1801, commonRow1802, commonRow1803, commonRow1804, commonRow1805, commonRow1806, commonRow1826, commonRow1808, commonRow1809, commonRow1810, commonRow510, commonRow1811, commonRow1812, commonRow1813, commonRow1814, commonRow1827, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1828, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1816]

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

end MartonPFR.Certificate.Branch40.R5
