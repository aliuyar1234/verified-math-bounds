import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch51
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
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91

open Convexity

namespace MartonPFR.Certificate.Klbranch51.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,142,50,85,19,5,135,229,30,111,105,403,60,9,283,284,210,27,28,8,29,18,3,437,438,439,182,139,171,645,22,639,446,447,448,452,453,426,454,405,457,451,449,458,459,460,252,450,462,62,110,461,463,464,465,294,130,295,223,186,368,455,692,108,101,12,808,809,46,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,380,381,382,44,476,477,478,479,480,102,66,103,274,481,699,38,646,502,47,501,14,15,84,16,113,57,55,114,59,116,98,119,239,719,720,807,122,466,486,488,90,45,487,123,124,69,786,81,80,93,126,127,491,492,493,693,694,140,141,25,117,138,412,413,143,144,787,406,129,4,498,145,390,226,500,224,490,154,503,504,474,674,505,20,196,350,675,683,172,166,167,173,227,475,509,510,408,863,860,861,518,526,527,190,514,515,731,732,165,705,706,707,389,391,665,666,667,723,724,725,401,402,864,865,220,221,553,256,554,739,529,530,499,396,531,532,533,534,535,536,537,538,539,540,541,542,543,222,544,545,546,547,816,548,550,655,61,728,681,551,91,17,96,230,100,24,7,682,153,232,82,556,415,392,416,555,684,441,695,696,240,559,37,242,261,11,245,561,557,562,257,685,558,565,686,104,566,248,427,149,251,687,160,572,573,574,575,568,580,581,582,782,632,631,583,584,585,586,587,588,589,590,591,592,571,570,578,579,445,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,1,2,1,2,1,1,2,1,1,2,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2], [(2,-21428876436798372636597745113463826546465358969579863789088837218322519318677557929138462619194587553362986107797475893250985298632137861162162417917516251327162702893739803527444210856817192338135866375089234470168863366285712630926386545392053058417154835395724047647311998434124441435365281456820541616488056317807563063016449252063040152632333284203806746313733399374375121335351004307209335251110154289908990625083825149458323519752860686871286608798583488941307182793252644210473238569982472668016291689330409647048054322940032456147248790074060229516342615868522463231795395737318532454114493277876633329933929460883025739355059932868215874151602442936664728860583914579165291019852), (1,-3443249831220521662494846194933996687735987669896376921045249829095440827609173113204871952069539821585411831803740314812960292863256436893337469879196237730206996825445726928067583495150236472985406669598790169265307304888611664712735679502157088663569264636834039253692284407645541170316522293163692818378660151381959265446813050323791936586920017972426898869190835089203364319630698225412244155213297828209178963217494460142251639677119647767266965716233809197862501566116654244313572409759617656994019485205356507897422126869022613908602210293000900850885298943809786033825727781661895488607375908788585319643727591624847430599250387852672885731761589512537932318440571401611668624522), (0,1905079813993577681685896495385417835892376346987353627206550778316203436918911961348535067339415230210137271536220650720969991690720527285365344670067864796852420795890265058425398878953372037226843339634521719257860418320920677313509002721917923596340008243384964401652463873516583320846713793368651844969970407899981858084086661160897017538221735066170997372175096778185158598780454291643218101237936556550099647723567131818748312934047913884304151001353686022572395284314131166210206781392882942828447222368982434935235836341698074694754357855295512763914607149633367200153608311657058493038333947854855376325553502034017117968325160039367400492321578119893405985361560413689057857375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow3, specialRow4, specialRow528, specialRow6, specialRow7, specialRow8, specialRow355, specialRow9, specialRow1237, specialRow357, specialRow13, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow21, specialRow22, specialRow23, specialRow24, specialRow362, specialRow768, specialRow639, specialRow1149, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow40, specialRow42, specialRow44, specialRow640, specialRow45, specialRow46, specialRow945, specialRow946, specialRow48, specialRow49, specialRow369, specialRow371, specialRow52, specialRow535, specialRow56, specialRow373, specialRow59, specialRow60, specialRow375, specialRow896, specialRow2093, specialRow61, specialRow63, specialRow845, specialRow2132, specialRow67, specialRow68, specialRow382, specialRow69, specialRow72, specialRow542, specialRow384, specialRow1154, specialRow950, specialRow1351, specialRow386, specialRow544, specialRow75, specialRow2028, specialRow387, specialRow644, specialRow2167, specialRow2030, specialRow76, specialRow77, specialRow2031, specialRow2096, specialRow715, specialRow81, specialRow82, specialRow2168, specialRow951, specialRow83, specialRow548, specialRow391, specialRow774, specialRow392, specialRow1116, specialRow89, specialRow395, specialRow93, specialRow94, specialRow2169, specialRow95, specialRow1695, specialRow646, specialRow96, specialRow97, specialRow776, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow106, specialRow107, specialRow108, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow120, specialRow401, specialRow122, specialRow555, specialRow402, specialRow126, specialRow1082, specialRow650, specialRow406, specialRow2170, specialRow1155, specialRow1380, specialRow412, specialRow2098, specialRow783, specialRow414, specialRow2136, specialRow653, specialRow654, specialRow1003, specialRow2171, specialRow420, specialRow154, specialRow423, specialRow156, specialRow425, specialRow159, specialRow161, specialRow1425, specialRow574, specialRow162, specialRow163, specialRow434, specialRow165, specialRow437, specialRow438, specialRow577, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow170, specialRow664, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow580, specialRow175, specialRow177, specialRow180, specialRow181, specialRow581, specialRow453, specialRow184, specialRow667, specialRow727, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow582, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow196, specialRow197, specialRow466, specialRow198, specialRow1005, specialRow204, specialRow206, specialRow207, specialRow208, specialRow209, specialRow210, specialRow212, specialRow214, specialRow215, specialRow730, specialRow216, specialRow217, specialRow219, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow221, specialRow222, specialRow223, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow242, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow2172, specialRow2173, specialRow2174, specialRow1052, specialRow1086, specialRow1087, specialRow2175, specialRow1089, specialRow2176, specialRow1091, specialRow2177, specialRow2178, specialRow2179, specialRow2180, specialRow2181, specialRow1097, specialRow2182, specialRow1099, specialRow2183, specialRow2184, specialRow2185, specialRow2186, specialRow2187, specialRow1105, specialRow2075, specialRow2188, specialRow1107, specialRow2189, specialRow2190, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow936, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow331, specialRow515, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow2191, specialRow2192, specialRow1112, specialRow2193, specialRow1114]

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

end MartonPFR.Certificate.Klbranch51.R5
