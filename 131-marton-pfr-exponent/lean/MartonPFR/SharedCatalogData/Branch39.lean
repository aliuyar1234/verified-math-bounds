import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch39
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common75

open Convexity

namespace MartonPFR.Certificate.Branch39.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,102,104,44,528,527,526,142,50,85,105,275,379,3,26,96,229,30,111,19,9,283,284,210,27,28,29,18,22,440,645,639,446,447,448,452,453,426,460,405,457,458,459,252,451,450,449,62,110,462,461,463,464,465,294,130,295,20,186,128,368,5,224,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,66,103,100,534,548,47,699,501,646,4,60,498,490,14,15,84,16,113,57,55,114,59,116,537,545,69,122,61,427,274,540,481,81,80,93,126,127,539,532,45,491,492,493,455,692,693,466,694,90,487,546,535,139,140,141,25,117,138,547,542,412,403,413,143,144,406,129,158,227,49,145,390,226,500,154,38,502,503,486,504,135,505,533,541,196,350,675,683,171,172,166,173,37,508,474,475,509,510,408,703,704,514,515,705,706,707,516,517,518,520,208,521,392,393,733,734,91,82,401,402,220,221,529,530,499,396,531,536,488,538,543,222,544,167,550,655,571,681,551,193,194,195,230,553,554,555,123,386,387,71,682,556,24,17,153,232,246,181,650,415,416,239,454,684,558,557,561,441,695,696,242,261,559,254,562,257,685,563,565,686,566,256,149,248,251,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-1200656680649583316036180654718373757468177616812773621248750256402228341001288884290516198028263513380325576115424897023252181937413164878254847600144539471948768076005506905072928097646794647602918807983787550043971805520121950184682940300675468043451826589515386305342393135848230667795464002410381321996258141626028448664315541912129061316928241731651910445850853071066892909212451015334289223351552391020306099152117291570262861508303110401351690802852152679122548233518183120674576662293435143805586897466285114067808118813669246581528169943416432986189900819831977011167512770641277195385373189791146689251607520054913276227794440331044020812890710330617308784408721479003386824159599546755150882836820277779540923852072616930353102), (1,-992697636456164821151325194415436311492425308464210519946248913903601418853877546246333376355810160748575780294564641068649146924755551741299103169221964701759558398046898049047630920442721865047713419068066084754013841538425434886162592051202820942943235178937399357809018072801262150395646980452702889656138284661337887989949696911821131869027172782613179662133939869395452450640925901423540583155040491679695075047648203173908288641597482855613049884800008515463378954656863796423531811701407930527485482634764579429208878235364094048158547073864445529720168494024105124554029615357943233683144299515284744214092130205486182324502367207458764957564844210662825196838096297955922543723202738651497081488388509068098926470647036044637954), (0,202152783263633811209462702769203631904116952010505896928299592021450444053168254821630947140741888947418832225100444215726856240558163178006019535883673082241604212313147344436450070915453866343592433124795008340277863157912360649449429520651624719031731533616966828906588368953453415650137449090913232014874967539456272827210603634113267811871080475502918965914158997344042594306146778266453148707160914950230717942579122697656947766874616358763517211084351482365883706666973646630666893708035823941500212781377102423664400824068282005407770489899618752091975904869620976941649828220122164136302268522378012335321009313955111762455264612864697722984002718012863714536208326415736823710494338617149744809248542980156784614261519039609375)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow761, commonRow3, commonRow1126, commonRow4, commonRow6, commonRow8, commonRow538, commonRow539, commonRow372, commonRow9, commonRow10, commonRow377, commonRow1783, commonRow378, commonRow379, commonRow15, commonRow17, commonRow540, commonRow1784, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow1009, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow831, commonRow44, commonRow919, commonRow45, commonRow544, commonRow545, commonRow636, commonRow767, commonRow1785, commonRow1782, commonRow47, commonRow49, commonRow51, commonRow53, commonRow54, commonRow832, commonRow547, commonRow548, commonRow769, commonRow60, commonRow62, commonRow404, commonRow64, commonRow922, commonRow66, commonRow1786, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow73, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow639, commonRow416, commonRow80, commonRow640, commonRow418, commonRow422, commonRow878, commonRow556, commonRow423, commonRow89, commonRow879, commonRow90, commonRow641, commonRow91, commonRow93, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow104, commonRow105, commonRow106, commonRow429, commonRow108, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow558, commonRow117, commonRow119, commonRow560, commonRow1527, commonRow778, commonRow121, commonRow643, commonRow880, commonRow126, commonRow127, commonRow644, commonRow881, commonRow128, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow645, commonRow1359, commonRow445, commonRow563, commonRow708, commonRow143, commonRow144, commonRow709, commonRow1138, commonRow566, commonRow711, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow654, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow655, commonRow176, commonRow573, commonRow656, commonRow183, commonRow720, commonRow575, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow463, commonRow200, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow660, commonRow580, commonRow582, commonRow208, commonRow209, commonRow791, commonRow211, commonRow584, commonRow215, commonRow723, commonRow480, commonRow220, commonRow1749, commonRow222, commonRow223, commonRow225, commonRow1787, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1788, commonRow1789, commonRow1790, commonRow1791, commonRow1792, commonRow1793, commonRow1794, commonRow1795, commonRow1796, commonRow1797, commonRow1798, commonRow1799, commonRow1800, commonRow1801, commonRow1802, commonRow1803, commonRow1804, commonRow1805, commonRow1806, commonRow1807, commonRow1808, commonRow1809, commonRow1810, commonRow510, commonRow1811, commonRow1812, commonRow1813, commonRow1814, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1815, commonRow1816]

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

end MartonPFR.Certificate.Branch39.R5
