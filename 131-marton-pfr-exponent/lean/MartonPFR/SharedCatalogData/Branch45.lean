import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch45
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
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common79
import MartonPFR.ResolvedData.Common80

open Convexity

namespace MartonPFR.Certificate.Branch45.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,142,50,85,643,119,96,19,5,135,229,30,111,9,283,284,210,26,275,28,8,29,18,645,22,105,639,15,25,14,98,446,447,448,452,453,426,454,294,145,455,456,458,459,460,252,20,462,537,536,461,463,464,465,186,128,368,224,46,108,151,178,691,12,73,451,450,539,541,35,471,68,120,86,473,88,39,380,381,382,44,101,102,66,103,100,274,61,4,60,533,498,481,699,646,508,47,501,84,16,113,545,155,69,156,122,466,486,488,130,81,80,93,126,127,449,547,532,477,45,491,492,493,90,222,160,693,694,62,64,133,427,546,110,139,140,141,497,223,117,138,412,403,413,246,247,650,651,487,499,390,226,500,653,654,490,154,503,504,124,476,479,655,656,657,658,659,143,505,749,196,350,535,171,172,166,173,38,502,474,227,475,408,520,703,704,514,515,729,730,516,517,6,181,553,554,665,666,667,521,392,393,91,401,402,220,221,523,104,525,528,529,530,295,692,396,531,534,538,540,542,543,544,674,548,167,550,675,7,70,230,219,551,71,682,556,415,416,82,24,17,55,153,232,518,681,114,683,555,684,239,57,557,558,695,696,240,11,559,561,254,562,257,685,241,242,563,565,441,686,566,149,258,251,687,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2], [(2,-363091231462238709853995550598205778606834227821849413313268537451431342623162100756160097637922363365404092875409160691228598919442302171673014774789449674316462078004563553658123172687724341088968949186689374308905682927919084465028420479175594120832191262237105034852417629720349431193079734907604264343506893196388646890146231552280982976220749382866152100391548810536598789994259708158583595867141139850748899622846621807629489588550529164000503953056167594561666999532719292005184117545148866324655514187558351516429344066252832383846476943616471258592297017998654114370688143754823020071621192532429147262501476911995857089417426282779132449649669980196), (1,-16420572295238038212218603240309731867385573152377592558312127738690537507693070432002125158452963578367260038023594294227701959975593270585267927055244575490304010280015498475737195704175505689384359265346735899330708659555061082217846786527630210491797840890811990973420076755069552185128103184365774036119237995200647104731415803438733415248787622998941006293984338202776241583117699793599728858581733188135660126293596610388500087817384945468855292975246484322729435937813490181511165335802640914518827188656425434034099376066176418178243785046615733784504386873743144720045835115818703798871172667033311382596825357535633068818978584710775921332452926782), (0,13044777175713322273941330245820011000067315038482384249721858955349563197661108800873912000067188993459518220330405096935297698900682748710423018682702671474891718102842374904576193430838262117460810244211928259872251392486187851358449004145608127391558366044787874846507045348235661737989825149099043182167765655428130783366882045493504456155491466221235392191685683068702953369676190790273765027865129585978625401129403483276925123168340717384874694715537784608482908080894663176163340762666877809530417551971537079505176295811581943893489027708811829015379628241409917641849075647955838328895285615512126180773948425483810150667473305734860438519500324019)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow3, commonRow4, commonRow368, commonRow6, commonRow8, commonRow538, commonRow539, commonRow9, commonRow1905, commonRow376, commonRow10, commonRow377, commonRow12, commonRow13, commonRow379, commonRow15, commonRow16, commonRow381, commonRow1781, commonRow19, commonRow21, commonRow384, commonRow541, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow31, commonRow32, commonRow763, commonRow33, commonRow1181, commonRow35, commonRow37, commonRow765, commonRow38, commonRow39, commonRow40, commonRow44, commonRow634, commonRow919, commonRow45, commonRow1454, commonRow545, commonRow46, commonRow767, commonRow47, commonRow48, commonRow49, commonRow53, commonRow56, commonRow58, commonRow60, commonRow61, commonRow1010, commonRow62, commonRow63, commonRow64, commonRow65, commonRow66, commonRow1131, commonRow70, commonRow771, commonRow71, commonRow73, commonRow1050, commonRow74, commonRow702, commonRow412, commonRow413, commonRow77, commonRow78, commonRow639, commonRow416, commonRow80, commonRow834, commonRow82, commonRow418, commonRow554, commonRow83, commonRow86, commonRow87, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow427, commonRow96, commonRow97, commonRow926, commonRow776, commonRow99, commonRow100, commonRow102, commonRow428, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow430, commonRow432, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow113, commonRow114, commonRow434, commonRow558, commonRow117, commonRow119, commonRow560, commonRow1295, commonRow121, commonRow1520, commonRow437, commonRow123, commonRow561, commonRow644, commonRow128, commonRow1296, commonRow443, commonRow130, commonRow137, commonRow707, commonRow708, commonRow143, commonRow144, commonRow448, commonRow146, commonRow147, commonRow1906, commonRow838, commonRow649, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow153, commonRow154, commonRow155, commonRow156, commonRow158, commonRow160, commonRow568, commonRow932, commonRow164, commonRow167, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow573, commonRow177, commonRow656, commonRow178, commonRow182, commonRow183, commonRow184, commonRow575, commonRow186, commonRow187, commonRow188, commonRow189, commonRow190, commonRow191, commonRow192, commonRow193, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow577, commonRow721, commonRow200, commonRow201, commonRow203, commonRow204, commonRow206, commonRow580, commonRow581, commonRow207, commonRow208, commonRow209, commonRow210, commonRow791, commonRow211, commonRow212, commonRow213, commonRow214, commonRow215, commonRow216, commonRow480, commonRow220, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1907, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow251, commonRow254, commonRow933, commonRow256, commonRow257, commonRow258, commonRow259, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow265, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow271, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow279, commonRow280, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow727, commonRow1908, commonRow1909, commonRow730, commonRow731, commonRow1910, commonRow1911, commonRow1912, commonRow735, commonRow1913, commonRow1914, commonRow738, commonRow1915, commonRow1916, commonRow741, commonRow1917, commonRow1918, commonRow743, commonRow1919, commonRow1920, commonRow746, commonRow1921, commonRow1922, commonRow749, commonRow1923, commonRow751, commonRow1924, commonRow1925, commonRow316, commonRow317, commonRow318, commonRow320, commonRow321, commonRow322, commonRow323, commonRow324, commonRow325, commonRow326, commonRow617, commonRow327, commonRow328, commonRow329, commonRow330, commonRow331, commonRow332, commonRow333, commonRow619, commonRow334, commonRow335, commonRow336, commonRow337, commonRow340, commonRow341, commonRow342, commonRow343, commonRow344, commonRow345, commonRow346, commonRow347, commonRow348, commonRow349, commonRow350, commonRow351, commonRow352, commonRow353, commonRow1173, commonRow354, commonRow531, commonRow356, commonRow357, commonRow755, commonRow756, commonRow693, commonRow759]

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

end MartonPFR.Certificate.Branch45.R5
