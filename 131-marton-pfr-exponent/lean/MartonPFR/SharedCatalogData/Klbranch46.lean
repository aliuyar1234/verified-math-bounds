import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch46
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
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special58
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special80
import MartonPFR.ResolvedData.Special81
import MartonPFR.ResolvedData.Special82
import MartonPFR.ResolvedData.Special83

open Convexity

namespace MartonPFR.Certificate.Klbranch46.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,142,50,85,105,275,379,3,643,119,96,71,68,69,19,9,283,284,210,27,28,29,18,30,437,438,439,645,22,639,446,447,448,449,450,451,454,405,457,458,459,453,460,252,239,462,561,557,536,538,61,427,537,540,461,463,464,465,186,368,5,224,46,108,151,178,691,155,70,156,72,12,73,539,542,35,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,47,699,501,646,14,15,84,16,113,57,55,114,59,116,545,122,90,45,466,486,487,488,123,124,139,171,182,786,60,274,481,490,396,81,80,93,126,127,532,491,492,493,129,693,694,131,62,132,64,133,130,546,110,4,498,140,141,25,117,138,412,403,413,111,143,144,227,49,145,390,226,500,154,503,504,158,135,505,533,452,426,547,534,541,499,223,20,196,350,535,165,166,675,683,98,702,172,173,174,175,176,177,37,38,508,502,474,475,509,510,408,703,704,526,527,190,514,515,778,779,553,554,407,455,521,392,393,401,402,220,221,529,530,295,692,543,222,544,548,167,550,655,523,525,24,17,229,780,781,56,152,91,82,551,230,100,681,720,242,495,153,232,518,642,208,556,555,415,416,684,558,441,695,696,240,559,261,11,245,562,257,685,565,686,104,566,248,251,160,531,798,246,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1], [(2,-155343139537696574152661301411487386201658154016443011205047033591361798717126969390947931434091578678107378983166737767830621257091711205034562325489821378820139876690912341755742190322722665507852347086119533293480847684673617052781487388493017888234391263415596594736436005415072312451044866426064058517704651502656025962197558038420992069860817895177630379354068471420854325690507871839663828492531274660171489063516225891757947277737048931013437657427671978237744948082883766279600709569461039484648819694648035038542867671948977411989585858923564898746517656597249152056997607792996837818259959905840764081044346173659154629378265359997619464194861494522812595943193779963927720144720160), (1,-40848641209636490274563343743531646116262149894073852093787533521572082537807776033890170896302156656279848668109035737544910179694472766476870666463093575466946798514520690666587845440324924661513013652750679984243746142704469566630655567909152052627159180815096423020449683239933867597526029250093444997127786948355155062552342120766572663180600595533083929662056236240149566183569145496599860968006712995567828947900318737920079898805163456371637458308250690048979887061750785104511127354759180421874915233776323771000537007764422747881098993775542888621738313448626496718836125014972620071513289036031912764428527279727667727190099024638361623789377766852536513873788299320240287156518932), (0,17923908413988215664223356585829398217606138826259016315903320671901495337648390790839732003982176447020784869103503485469328315568463184201495164937822252343753575052283957350514794958794319541333695370704283713201830306027927649223054652151509445547461666055888547673653691537744203177989362095549881615895313095430041751880361781026152656242299783999798864562838143272325579774469489648941710697039605184980477874865698430960136802533196108933196545643290742937697446704238152555991411404998469134398679654004614946260693235927174144813291810638376206685789005427871411464889457502085396408045617598365144770705961948371029412506245086188517626401675335378297968613519602986472454737369375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1, specialRow3, specialRow708, specialRow527, specialRow5, specialRow7, specialRow8, specialRow355, specialRow9, specialRow357, specialRow13, specialRow358, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow943, specialRow1756, specialRow1489, specialRow23, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow838, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow42, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow48, specialRow49, specialRow369, specialRow841, specialRow370, specialRow51, specialRow371, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow842, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow642, specialRow63, specialRow67, specialRow68, specialRow540, specialRow999, specialRow69, specialRow383, specialRow847, specialRow897, specialRow541, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow1934, specialRow543, specialRow74, specialRow1351, specialRow712, specialRow1491, specialRow643, specialRow386, specialRow544, specialRow75, specialRow644, specialRow76, specialRow77, specialRow848, specialRow715, specialRow82, specialRow951, specialRow716, specialRow391, specialRow86, specialRow87, specialRow90, specialRow91, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow105, specialRow107, specialRow111, specialRow398, specialRow112, specialRow114, specialRow118, specialRow119, specialRow648, specialRow120, specialRow401, specialRow720, specialRow123, specialRow124, specialRow125, specialRow1977, specialRow1978, specialRow1979, specialRow127, specialRow1495, specialRow1082, specialRow1496, specialRow850, specialRow649, specialRow650, specialRow406, specialRow408, specialRow651, specialRow132, specialRow133, specialRow412, specialRow562, specialRow563, specialRow140, specialRow653, specialRow141, specialRow142, specialRow147, specialRow1201, specialRow1698, specialRow569, specialRow152, specialRow420, specialRow657, specialRow154, specialRow423, specialRow156, specialRow658, specialRow571, specialRow426, specialRow1954, specialRow161, specialRow427, specialRow959, specialRow724, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow438, specialRow575, specialRow440, specialRow577, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow170, specialRow665, specialRow172, specialRow448, specialRow173, specialRow579, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow583, specialRow195, specialRow797, specialRow463, specialRow584, specialRow196, specialRow197, specialRow585, specialRow199, specialRow1005, specialRow1836, specialRow586, specialRow218, specialRow587, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1980, specialRow1981, specialRow1982, specialRow1354, specialRow1388, specialRow1389, specialRow1355, specialRow1983, specialRow1984, specialRow1985, specialRow1358, specialRow1986, specialRow1987, specialRow1988, specialRow1989, specialRow1990, specialRow1991, specialRow1992, specialRow1401, specialRow1993, specialRow1994, specialRow1995, specialRow1996, specialRow1997, specialRow1998, specialRow298, specialRow1999, specialRow1409, specialRow2000, specialRow2001, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow621, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow699, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow2002, specialRow344, specialRow345, specialRow625, specialRow2003, specialRow2004, specialRow2005, specialRow1374]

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

end MartonPFR.Certificate.Klbranch46.R5
