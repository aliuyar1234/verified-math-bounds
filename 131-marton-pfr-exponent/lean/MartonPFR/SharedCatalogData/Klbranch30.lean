import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch30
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
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66

open Convexity

namespace MartonPFR.Certificate.Klbranch30.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,142,50,85,105,275,379,3,26,96,71,68,69,9,27,785,19,60,5,403,283,284,210,29,18,30,22,44,440,526,700,645,639,446,447,448,449,450,451,452,453,426,459,558,458,405,457,460,252,454,239,462,701,518,20,186,128,368,561,531,135,427,546,155,70,156,72,12,73,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,274,481,47,699,501,646,111,91,112,62,4,535,110,498,490,14,15,84,16,113,537,545,122,466,486,488,130,90,123,124,489,406,547,45,491,492,493,455,692,693,694,131,132,64,133,139,140,141,25,117,138,412,413,143,144,108,129,158,557,544,46,227,49,145,390,226,500,224,154,538,38,502,503,504,80,505,61,533,540,499,223,196,350,165,166,246,225,222,702,171,172,173,174,175,176,177,37,508,474,475,509,510,514,515,521,392,393,220,221,28,529,530,295,396,532,536,542,543,487,548,167,550,758,523,520,525,748,408,386,387,551,552,401,402,516,517,553,554,555,24,17,682,178,802,415,416,230,803,804,805,232,229,708,104,709,681,181,650,684,695,696,559,242,261,254,257,563,565,566,256,248,461,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-1072251036512633908754917088625680274090671004607019373021121512926475079502464750728968938912175794853755735052533932692405484449251279320610623218326486986740166621251819663797567637143348357776725909712992226168454334770699006505962352774465866305578680653904199496999934882732110081560063165618782854384564473317704345876391120489159015784808139886621610748766244100097777721254443018714187469689133834945073666663242539910223424949993285626105592236970261787165985022157831698849109843021981004676983262376854569461443902937082277900289645819777304422726261287435631433619940753055107279403968143169766057632887487596867900304908646), (1,-526058336251022701670048847952399213358058796434794937877282364273308928053747716336340825866381910992812745636684682099798393487010022434399834009447421175229125668412818941610139159683040130649091387389087264434272982375849201444795412970870682751053697826646688497459224428097632168122788832600347541348509609650687450932192252103875487566092454735631881798934993577861119997828881586522329944731125542821784913998716860177839839236293384751589000020950203322305975666635062803126389105071415087495306266617897763408426841900104700388434877858398181409839157102825590453685050764768278612368660952976504508290337322271093901258189067), (0,158670945806538190738549467321550598598439448457065806305781254177078589531786295484956384536765401288309443984255494479802533699017720069361325374834710288495403676503169956778817682948525811750166959897100841436773702877272644340887852563356227753240547750469854656877597095030514997093156205920752219874791722736796549949837324086411297586328706608945478333854746388397570033559842941464988143162053488394088824630546018618789566436113765971951378656332979004011012848669894505913080999279391641128547730296433026397193966358578644939088837677686295960354417787153997919811368333650638457356456301877979888834013946592602598286962250)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1236, specialRow3, specialRow708, specialRow527, specialRow5, specialRow354, specialRow6, specialRow7, specialRow355, specialRow356, specialRow529, specialRow357, specialRow13, specialRow358, specialRow14, specialRow942, specialRow16, specialRow17, specialRow19, specialRow637, specialRow21, specialRow530, specialRow638, specialRow1375, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow893, specialRow840, specialRow44, specialRow996, specialRow46, specialRow47, specialRow946, specialRow49, specialRow50, specialRow997, specialRow52, specialRow1198, specialRow535, specialRow53, specialRow54, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow896, specialRow1153, specialRow1418, specialRow642, specialRow63, specialRow65, specialRow845, specialRow67, specialRow379, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow541, specialRow72, specialRow73, specialRow711, specialRow543, specialRow74, specialRow712, specialRow643, specialRow386, specialRow714, specialRow544, specialRow77, specialRow82, specialRow951, specialRow716, specialRow90, specialRow91, specialRow95, specialRow96, specialRow97, specialRow552, specialRow776, specialRow98, specialRow100, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow112, specialRow114, specialRow119, specialRow648, specialRow120, specialRow720, specialRow554, specialRow1494, specialRow123, specialRow777, specialRow557, specialRow781, specialRow558, specialRow559, specialRow130, specialRow404, specialRow131, specialRow407, specialRow723, specialRow1199, specialRow1200, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow783, specialRow1000, specialRow140, specialRow142, specialRow654, specialRow784, specialRow145, specialRow566, specialRow1201, specialRow954, specialRow417, specialRow419, specialRow787, specialRow152, specialRow1535, specialRow156, specialRow157, specialRow424, specialRow572, specialRow659, specialRow792, specialRow573, specialRow959, specialRow724, specialRow431, specialRow432, specialRow793, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow578, specialRow167, specialRow442, specialRow446, specialRow665, specialRow172, specialRow173, specialRow666, specialRow174, specialRow580, specialRow175, specialRow179, specialRow181, specialRow453, specialRow185, specialRow187, specialRow727, specialRow188, specialRow1279, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow796, specialRow582, specialRow583, specialRow195, specialRow460, specialRow463, specialRow584, specialRow196, specialRow585, specialRow199, specialRow1005, specialRow1203, specialRow467, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow1570, specialRow1571, specialRow1572, specialRow1573, specialRow1574, specialRow1575, specialRow1576, specialRow1577, specialRow1578, specialRow1579, specialRow1580, specialRow1581, specialRow1582, specialRow1583, specialRow1584, specialRow1585, specialRow1586, specialRow1587, specialRow1588, specialRow1589, specialRow1590, specialRow1591, specialRow1592, specialRow298, specialRow1593, specialRow1594, specialRow1595, specialRow1596, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow345, specialRow625, specialRow1597, specialRow1598, specialRow1599, specialRow1600, specialRow1601]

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

end MartonPFR.Certificate.Klbranch30.R5
