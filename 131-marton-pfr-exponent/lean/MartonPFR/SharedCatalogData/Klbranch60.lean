import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch60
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
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special97
import MartonPFR.ResolvedData.Special98
import MartonPFR.ResolvedData.Special99

open Convexity

namespace MartonPFR.Certificate.Klbranch60.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,7,8,4,5,6,17,12,18,142,50,85,105,379,3,643,119,96,229,30,111,24,15,25,19,9,283,284,210,27,28,29,437,438,439,182,139,171,22,44,440,526,773,174,645,639,446,447,448,452,453,426,405,457,458,459,460,252,450,449,462,62,110,461,463,464,465,294,130,295,223,655,11,675,114,753,683,20,186,128,368,455,135,692,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,98,100,60,274,481,14,84,16,113,656,657,658,801,57,55,59,116,537,545,530,69,122,90,123,124,786,81,80,93,126,127,451,539,532,45,491,492,493,693,466,694,131,132,64,133,754,487,140,141,117,138,412,403,413,143,144,406,129,158,498,145,390,226,500,776,777,224,490,378,56,152,153,154,47,38,501,502,503,486,504,505,427,61,546,540,547,534,196,350,172,166,173,175,176,177,37,508,474,227,475,509,510,408,514,515,731,732,181,778,779,642,389,391,82,220,221,529,499,396,531,533,535,536,488,538,541,542,543,222,544,816,548,167,550,551,230,401,402,681,553,554,555,91,853,854,855,856,857,858,232,518,556,415,392,416,239,454,684,441,695,696,240,559,242,261,245,561,557,562,257,685,558,565,686,104,566,248,699,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,2,1,1,2,1,1,1,1,2,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,2], [(2,-507030976386384542924951338791614230925933620313285534691081693920929951504465644828308998006649731276267110514428732474527510190394014757130816848591702410938914936895504637629971320006133323626125994597938114019283661023587281228225053712606744493816315685513576605365415882638812591018324516567319404435023571689675776486073631907520520846038346143647430185560234840143149707723506089954752239844353501520303228931663676685386039324168208972865017828993902791174552813117773123430864006377155628181717802587102362958672643205901757732883963541600065764726864400129572889411496555092300101366644151098890196337296201427996484716280733743182829532438335497195327507422088850961572608119149588253500), (1,-39585975043262876582868894898881519433027212650134789398666232505397103685302243289781924276426576481543780633658187968874240124704173201533431581902805101445927067432697519931349887492905342400825730317181330075152755495652396538109308177082416293716046097622308003628545215539754494515574412639497391749120896473700127064582538337221781686977960191323829460289521778033557850333702546154062604986491083637835355637069587983624255738205928416997563521946125944724117591326668558268547182572352462428839308343116059190254871992116099881151169899045252148602469111073736864003543588373840852574729352432836477088160748989015893100589531332673793689056224127108362644549351749920056944778420690621757), (0,27950323522237750581996845840504785898075340475900615587801886474164484189383562668505409682364213312520272966720894530931176607022882141289822433073812472232280362937791279859775952323932582362291788572561049634041502167349078193336106755431467435237575850012111655370195782283789770639402931195904729464592746044958317932634731152165879556955045605453528546771898277301356046480450659382206273607884508719358165120450390093437105053630448963628762758158837120652252031378697338341974500013417641161509239708502876326655542615389668697511303671665522349416652366190273365159427212017098945561127365802850530407836443113612505955501914326892629639493090561726802678950103084939669633085647642979750)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow1, specialRow2372, specialRow351, specialRow3, specialRow708, specialRow527, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow9, specialRow1237, specialRow356, specialRow10, specialRow357, specialRow13, specialRow14, specialRow16, specialRow18, specialRow19, specialRow20, specialRow21, specialRow22, specialRow23, specialRow24, specialRow362, specialRow767, specialRow638, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow38, specialRow44, specialRow2016, specialRow640, specialRow996, specialRow2225, specialRow46, specialRow47, specialRow49, specialRow369, specialRow371, specialRow998, specialRow52, specialRow535, specialRow53, specialRow54, specialRow770, specialRow771, specialRow56, specialRow373, specialRow59, specialRow60, specialRow896, specialRow1153, specialRow2093, specialRow61, specialRow63, specialRow2373, specialRow64, specialRow1717, specialRow845, specialRow2132, specialRow66, specialRow1419, specialRow67, specialRow380, specialRow68, specialRow69, specialRow846, specialRow847, specialRow72, specialRow384, specialRow1351, specialRow712, specialRow643, specialRow386, specialRow544, specialRow75, specialRow2028, specialRow644, specialRow2030, specialRow77, specialRow2031, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow389, specialRow716, specialRow2374, specialRow548, specialRow391, specialRow86, specialRow2195, specialRow392, specialRow89, specialRow549, specialRow95, specialRow96, specialRow776, specialRow98, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow399, specialRow401, specialRow720, specialRow402, specialRow1377, specialRow1045, specialRow1495, specialRow649, specialRow650, specialRow2170, specialRow723, specialRow132, specialRow410, specialRow2375, specialRow412, specialRow414, specialRow140, specialRow144, specialRow146, specialRow147, specialRow2049, specialRow2050, specialRow2099, specialRow151, specialRow569, specialRow570, specialRow420, specialRow2052, specialRow154, specialRow156, specialRow658, specialRow426, specialRow161, specialRow1425, specialRow2054, specialRow724, specialRow163, specialRow434, specialRow165, specialRow1426, specialRow166, specialRow2198, specialRow437, specialRow577, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow170, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow184, specialRow187, specialRow727, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow960, specialRow796, specialRow582, specialRow583, specialRow195, specialRow797, specialRow463, specialRow196, specialRow197, specialRow465, specialRow798, specialRow1005, specialRow1161, specialRow730, specialRow588, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow857, specialRow2140, specialRow2141, specialRow860, specialRow2142, specialRow2143, specialRow2144, specialRow2145, specialRow865, specialRow2147, specialRow2148, specialRow868, specialRow2150, specialRow2151, specialRow2152, specialRow2153, specialRow873, specialRow2155, specialRow2156, specialRow876, specialRow2158, specialRow2159, specialRow2160, specialRow2075, specialRow2161, specialRow881, specialRow2163, specialRow2164, specialRow697, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow515, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow884, specialRow2165, specialRow886, specialRow834, specialRow2376]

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

end MartonPFR.Certificate.Klbranch60.R5
