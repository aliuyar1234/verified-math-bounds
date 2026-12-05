import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch7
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

open Convexity

namespace MartonPFR.Certificate.Branch7.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,98,119,643,7,8,17,12,18,142,50,85,96,229,30,111,5,105,275,403,60,19,9,283,284,210,26,28,29,437,438,439,22,44,440,526,700,645,639,446,447,448,294,145,455,456,405,457,458,459,453,460,252,20,450,426,449,454,239,462,62,110,701,518,461,463,464,465,130,295,102,477,135,499,160,692,186,128,368,396,224,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,380,381,382,476,478,479,480,101,66,103,274,481,4,498,490,14,15,84,16,113,57,55,114,59,116,42,485,69,122,90,37,47,647,648,81,80,93,126,127,451,539,547,45,491,492,493,129,693,466,694,487,497,139,140,141,25,117,138,561,557,538,542,452,548,412,413,143,144,406,158,390,226,500,154,91,157,38,501,502,503,486,504,124,655,656,657,658,659,505,427,61,546,540,534,541,196,350,675,683,171,172,166,702,173,474,227,475,509,510,520,703,704,514,515,705,706,707,213,181,516,517,521,392,393,82,401,402,220,221,527,529,530,531,532,533,535,536,537,488,543,222,544,545,167,550,676,551,408,553,554,555,123,244,679,680,556,147,230,24,153,246,650,232,708,104,709,415,416,684,558,441,695,696,240,11,242,261,559,245,562,257,685,563,565,686,566,248,699,251,223,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1], [(2,-814499007395747000197695203248927057078391747389046035052311106240313597780155931497185854738215854837173630283649171253011012094485283498617290305645271429036657998481671659840118690239226925533383800429229732280103893158957809927915605199594702236264941824974792601681676591771844528510028600231156774257733900692062871386541525265454829593233865614331522326022955829226801932331483822860616774311290388441445532960561889217478667684640681705415790779546395965429471130416787099284561151223441633103734055172605242049946982969118121733388683253077297514143178133485128016437496486827950269240075394907750522656839135014447119320205385601484314118095177879386173374259255179763745623375513323635946334800176910904768301203867984391142523068279477910038505193858), (1,-30908792361634756097539287349288854729965653088823766495104201623968146058421820337464007039170819731854911857440902906455626025055143481980051594044638681353123060129891665219715998323953625149227371350824584816657560254783345792171490002832994325350943884816069986570480597466069128069320083567812162233031015003656849310768596167759745117555784747632227981976691787966271660131371404117087784493129890402581043147613313108689431784344470652322933798053897227117466087655539644621971475773483392635499840394476393921586797598789980766264092049435511979586752697415743450891183167296401910572441984047373658834497255865564551847309359964356535577210568671203390860193641398890794317121817420085917776077140586740532072117171754096140403068832057553309237198341), (0,25321161244044320563392920333945562028801245138357302063040901666265423132441923491284634685174548691970068582923503601375179696897458636285774176327783651284244448869948275855854339674163809623149874145448859967716012874663387614966089719228247301390683317937539957828543465613817556395378645771509863620257018233158055732006520718755851274147735639721434648382698191473928852945516537162907414192229222768376308280445990988572998014553223831586556359901767136561873897123614498603057111745451975324133038805271763340049820668270218709155890470460759155490769664630263723790557916791728030386185907221811730375645188606154868635912477810551121880445604133685821843497146707407224666561426777678272734543488517293845243267661485793294074004664765533944522237500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow2, commonRow365, commonRow3, commonRow4, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow371, commonRow372, commonRow629, commonRow9, commonRow10, commonRow13, commonRow378, commonRow379, commonRow15, commonRow16, commonRow540, commonRow630, commonRow381, commonRow18, commonRow631, commonRow19, commonRow20, commonRow632, commonRow633, commonRow21, commonRow22, commonRow23, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow36, commonRow37, commonRow543, commonRow393, commonRow39, commonRow41, commonRow44, commonRow634, commonRow45, commonRow635, commonRow545, commonRow636, commonRow637, commonRow47, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow57, commonRow60, commonRow62, commonRow403, commonRow549, commonRow404, commonRow63, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow638, commonRow73, commonRow74, commonRow409, commonRow76, commonRow551, commonRow413, commonRow77, commonRow78, commonRow639, commonRow416, commonRow80, commonRow82, commonRow640, commonRow553, commonRow418, commonRow419, commonRow420, commonRow83, commonRow423, commonRow89, commonRow90, commonRow641, commonRow91, commonRow93, commonRow557, commonRow96, commonRow97, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow112, commonRow113, commonRow558, commonRow117, commonRow435, commonRow118, commonRow119, commonRow560, commonRow120, commonRow121, commonRow643, commonRow124, commonRow644, commonRow562, commonRow443, commonRow444, commonRow645, commonRow131, commonRow646, commonRow136, commonRow138, commonRow139, commonRow140, commonRow647, commonRow648, commonRow649, commonRow451, commonRow150, commonRow152, commonRow650, commonRow154, commonRow155, commonRow158, commonRow159, commonRow651, commonRow455, commonRow652, commonRow653, commonRow164, commonRow166, commonRow654, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow655, commonRow176, commonRow573, commonRow177, commonRow656, commonRow182, commonRow183, commonRow575, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow189, commonRow191, commonRow194, commonRow658, commonRow196, commonRow197, commonRow198, commonRow577, commonRow200, commonRow464, commonRow203, commonRow204, commonRow205, commonRow466, commonRow206, commonRow659, commonRow660, commonRow580, commonRow581, commonRow582, commonRow583, commonRow209, commonRow211, commonRow213, commonRow661, commonRow217, commonRow218, commonRow219, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow252, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow663, commonRow664, commonRow665, commonRow666, commonRow667, commonRow668, commonRow669, commonRow670, commonRow671, commonRow672, commonRow673, commonRow674, commonRow675, commonRow676, commonRow677, commonRow678, commonRow679, commonRow680, commonRow681, commonRow682, commonRow683, commonRow684, commonRow685, commonRow510, commonRow686, commonRow687, commonRow688, commonRow689, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow534, commonRow691, commonRow692, commonRow693, commonRow628, commonRow694]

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

end MartonPFR.Certificate.Branch7.R5
