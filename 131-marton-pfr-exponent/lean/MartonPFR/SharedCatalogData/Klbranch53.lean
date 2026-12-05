import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch53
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
import MartonPFR.ResolvedData.Special38
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special93

open Convexity

namespace MartonPFR.Certificate.Klbranch53.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,19,190,6,5,7,8,17,12,18,105,379,3,792,93,81,135,139,171,172,229,30,111,24,15,25,9,283,284,210,27,28,29,182,645,22,639,405,457,458,459,453,460,448,252,450,426,449,454,239,85,462,62,110,274,61,536,533,461,463,464,465,655,11,675,114,753,683,186,368,455,692,46,108,151,178,691,155,68,70,156,72,73,119,35,720,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,60,481,452,534,548,50,793,794,14,84,16,113,55,116,447,446,537,545,530,69,122,90,123,124,80,126,127,45,491,492,493,693,466,694,656,754,487,130,140,141,117,138,547,542,412,403,413,143,144,787,406,129,4,498,47,227,49,145,390,226,500,224,160,490,154,38,501,502,503,486,504,474,674,505,427,546,540,499,223,20,196,350,166,225,222,173,475,509,510,408,523,525,703,704,514,515,731,732,705,706,707,518,778,779,553,554,91,82,522,524,526,527,220,221,529,295,396,531,532,535,488,538,539,541,543,544,816,167,550,728,681,551,451,401,402,98,702,682,556,853,854,855,856,230,153,857,858,232,415,392,416,555,684,557,96,441,695,696,240,37,242,261,559,245,561,562,257,685,558,565,686,104,566,248,699,149,251,687,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,1,2,2,2,1,2,2,2,2,1,2,2,1,2,2,2,1,2,1,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1], [(2,-318511471881550862175850828079777872571747390623688832803022644948343849571103984268945593026131863591774578474595573540829244582719950316860261387007860250762765985965953180912468319062703498786432290031981528274349815599159542734900398873381196991282652263321530717875128298565721964219335318310039580854740372461773945822998100103478911543565513883015133003165532255835664432245512427325043705343071696044876893463713996116375360859924955928670513821243079427732821241092169057529353482505905338510104280930649880174603722865653574734387539438285653299946902838711960288298875157848503625541639600925253765416461830190873499860951517185620474782727121758131561216832937780432895762053414835762), (1,-36139135093878818969488391118255279629800559033647632660267830376054429372118358377644640278018054094667360493555692225040184036298707742690958082244758968632396859850959319467723887528107483028078899016613615255186288039571807410433804644646914765355710525678373500746273824633523461363367666456039640946907533480205158938919023121479301066608021068956998742035467130998310187663241427341433041156637475474796568138517038949853592378026036044822174119606855531383784862469381047105858372435765893212839560875529160882054830894232556614251259341623115277595949786753424104125483362380966489662742137546850372826486774643568874398973224081861839306071497090854746478032454062915967296084288706484), (0,22800931595551703946647423844708366101679404816516630330114960269066614264080838011394061611895160940738261804087185792751100766248311685400003911536826118679621545197872897519146624162187933641163462395670234898049489991788801472401991434079713157959540744134258936762451172136929297992247085939841924486288256158230785854648696152773634538570747862060014077666754273960691458934437480262598239072946781593537023270797519542818300786527523178248374111057446437307568068242468982536988676774433118980743960481560950470982237850210231874680222085363351085400997943360430717355431652914085158297028200061291687957346067558743145298059678873661882100507445109105237147321462556748642380557733278500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow631, specialRow1, specialRow351, specialRow708, specialRow526, specialRow4, specialRow634, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow1237, specialRow357, specialRow16, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow1755, specialRow23, specialRow767, specialRow768, specialRow639, specialRow364, specialRow29, specialRow30, specialRow2224, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow368, specialRow532, specialRow44, specialRow533, specialRow996, specialRow2225, specialRow46, specialRow47, specialRow49, specialRow371, specialRow52, specialRow535, specialRow770, specialRow771, specialRow56, specialRow1533, specialRow373, specialRow2226, specialRow59, specialRow60, specialRow375, specialRow896, specialRow2093, specialRow61, specialRow642, specialRow63, specialRow845, specialRow2227, specialRow2132, specialRow67, specialRow380, specialRow1042, specialRow68, specialRow382, specialRow69, specialRow846, specialRow541, specialRow72, specialRow384, specialRow711, specialRow1351, specialRow386, specialRow714, specialRow544, specialRow75, specialRow2028, specialRow2030, specialRow77, specialRow2031, specialRow546, specialRow80, specialRow848, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow83, specialRow548, specialRow774, specialRow86, specialRow2035, specialRow89, specialRow394, specialRow395, specialRow549, specialRow550, specialRow551, specialRow95, specialRow646, specialRow96, specialRow552, specialRow776, specialRow98, specialRow99, specialRow100, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow109, specialRow111, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow648, specialRow120, specialRow401, specialRow122, specialRow126, specialRow779, specialRow1045, specialRow850, specialRow406, specialRow2170, specialRow723, specialRow560, specialRow132, specialRow901, specialRow137, specialRow654, specialRow565, specialRow147, specialRow2228, specialRow2049, specialRow419, specialRow2050, specialRow2229, specialRow420, specialRow657, specialRow2052, specialRow154, specialRow423, specialRow156, specialRow2230, specialRow2231, specialRow2232, specialRow1425, specialRow2054, specialRow430, specialRow574, specialRow162, specialRow163, specialRow2138, specialRow437, specialRow575, specialRow2233, specialRow577, specialRow578, specialRow441, specialRow167, specialRow446, specialRow170, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow1160, specialRow580, specialRow175, specialRow177, specialRow180, specialRow181, specialRow581, specialRow182, specialRow184, specialRow187, specialRow727, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow728, specialRow797, specialRow462, specialRow463, specialRow196, specialRow466, specialRow198, specialRow1161, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow242, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow962, specialRow2234, specialRow2235, specialRow912, specialRow2236, specialRow2237, specialRow2238, specialRow2239, specialRow970, specialRow2240, specialRow2241, specialRow2242, specialRow973, specialRow2243, specialRow2244, specialRow2245, specialRow2246, specialRow979, specialRow2247, specialRow2248, specialRow982, specialRow2249, specialRow2250, specialRow2251, specialRow2075, specialRow2252, specialRow988, specialRow2253, specialRow2254, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow991, specialRow992, specialRow2255, specialRow994]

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

end MartonPFR.Certificate.Klbranch53.R5
