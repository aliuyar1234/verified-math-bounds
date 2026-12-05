import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch63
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
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special79
import MartonPFR.ResolvedData.Special80
import MartonPFR.ResolvedData.Special82
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special97
import MartonPFR.ResolvedData.Special99
import MartonPFR.ResolvedData.Special100
import MartonPFR.ResolvedData.Special101

open Convexity

namespace MartonPFR.Certificate.Klbranch63.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,278,26,829,520,7,8,239,98,800,172,171,84,142,50,85,105,275,379,3,792,93,81,643,119,96,19,5,135,24,15,25,9,283,284,210,27,28,29,18,30,22,44,440,526,700,60,645,639,446,447,448,449,450,451,405,457,458,459,453,460,252,452,454,462,62,110,701,518,274,61,536,533,561,557,538,461,463,464,465,655,11,675,114,753,683,186,368,455,692,46,108,151,178,691,427,531,546,155,68,70,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,481,47,699,501,646,111,91,112,14,16,113,55,116,69,122,90,123,124,139,182,786,490,396,80,126,127,45,491,492,493,693,466,694,656,754,487,130,140,141,117,138,412,403,413,406,158,759,4,498,227,49,145,390,226,500,224,154,157,38,502,503,486,504,143,505,540,20,196,350,165,166,702,173,474,475,509,510,129,514,515,658,705,706,707,662,663,664,389,391,82,401,402,220,221,530,295,499,532,534,535,537,488,541,542,543,544,545,547,816,548,167,550,571,551,558,529,799,97,408,230,100,71,516,517,553,554,555,17,229,539,720,415,416,153,232,708,104,709,556,392,684,441,695,696,559,426,254,562,257,685,563,565,686,566,256,149,251,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1], [(2,-53474347727380984704846277562822855161720584197397858452964914008946566642200734684262055648775667857458166543746179752338059215714212531130594100726050127361568857402421687277592919878022891661556421079134044520856142424941404171797989505413588763240923245910692649066083071298081924922995837892807926182395443773885318511067262915290290490648412068533964061109590866809052700856248313478434491427412955305618796726042775182335796776972905779098080231751280986766478801077952257051078456176087187546275084284234514894200030037233844698369610848173051298176198878995276530672654799637944362437400414593754984149032562317148821492847346060960155155696084922368), (1,-42060881147059629961953703721482816532626458945787178554691274337938482138643777328480401269198099751405360756563667662561210485695225818132593944109173139023360751395142176461894529072448974586136830146329443491703053894641454369333317123381805144534561637144656917640283543991854286329049431717808408495488619717186493763077172548815333450866407814601228192237276347948273182703424703604267042610712183124047973127113043179481257150567136761766594816100873651010564325974023879207917171600849129192738223242599899843447091667753342753800584096829878693402530621659436098477041597433211433593313161818115152747563693686474069374183458021032923049740260569088), (0,8991766315580349109383137004285160377113254933934623743990213619449626598701916017035116870609150935601847950980949874860160694711558280792570409645340579270550284764306291793460747372480391737517171256961026057143375046517142411211673301345580996024657643238033092895511752504139038014985021810344264926507832376032546113186596133597424287656270044159095390989362662666714276392645456886214350012310988636240526901990365437442591072977101477498492674051571341232651433433289180103114430463000817049775828253869984103845418763226475987646544792564818567803161647868877724699807544269036701598023442442946608865345607347840157999175699462587756061448406354375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2006, specialRow1, specialRow2416, specialRow3, specialRow708, specialRow526, specialRow527, specialRow4, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow529, specialRow1148, specialRow357, specialRow1754, specialRow13, specialRow358, specialRow16, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow530, specialRow1755, specialRow943, specialRow23, specialRow767, specialRow768, specialRow639, specialRow364, specialRow995, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow369, specialRow370, specialRow51, specialRow371, specialRow52, specialRow535, specialRow770, specialRow771, specialRow56, specialRow373, specialRow59, specialRow1153, specialRow2417, specialRow2093, specialRow61, specialRow642, specialRow63, specialRow845, specialRow67, specialRow1795, specialRow380, specialRow68, specialRow69, specialRow846, specialRow72, specialRow73, specialRow543, specialRow74, specialRow386, specialRow544, specialRow2418, specialRow2028, specialRow387, specialRow2030, specialRow77, specialRow82, specialRow389, specialRow83, specialRow2034, specialRow548, specialRow952, specialRow774, specialRow392, specialRow395, specialRow549, specialRow94, specialRow95, specialRow97, specialRow552, specialRow776, specialRow99, specialRow100, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow109, specialRow110, specialRow111, specialRow112, specialRow114, specialRow115, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow401, specialRow2345, specialRow402, specialRow1377, specialRow1979, specialRow126, specialRow1044, specialRow2419, specialRow1081, specialRow650, specialRow406, specialRow408, specialRow1199, specialRow2420, specialRow2378, specialRow410, specialRow412, specialRow783, specialRow1001, specialRow414, specialRow2421, specialRow1798, specialRow653, specialRow144, specialRow147, specialRow417, specialRow567, specialRow2380, specialRow420, specialRow657, specialRow154, specialRow156, specialRow2231, specialRow572, specialRow957, specialRow1425, specialRow573, specialRow431, specialRow163, specialRow165, specialRow166, specialRow437, specialRow576, specialRow577, specialRow578, specialRow442, specialRow446, specialRow169, specialRow170, specialRow1427, specialRow172, specialRow173, specialRow906, specialRow725, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow185, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow795, specialRow960, specialRow582, specialRow728, specialRow583, specialRow195, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow798, specialRow1161, specialRow730, specialRow2060, specialRow1801, specialRow799, specialRow961, specialRow468, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1838, specialRow2422, specialRow2423, specialRow1911, specialRow1842, specialRow2424, specialRow2425, specialRow2426, specialRow2427, specialRow2428, specialRow2429, specialRow2430, specialRow1849, specialRow2431, specialRow2432, specialRow2433, specialRow2434, specialRow2435, specialRow2436, specialRow2437, specialRow1857, specialRow2438, specialRow2439, specialRow2440, specialRow2075, specialRow2441, specialRow1862, specialRow2442, specialRow2443, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow1110, specialRow1191, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow1931, specialRow336, specialRow2341, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow625, specialRow1865, specialRow2444]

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

end MartonPFR.Certificate.Klbranch63.R5
