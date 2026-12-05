import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch54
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
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special81
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special92
import MartonPFR.ResolvedData.Special94
import MartonPFR.ResolvedData.Special95

open Convexity

namespace MartonPFR.Certificate.Klbranch54.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,7,8,142,50,85,3,792,93,81,436,96,70,19,5,135,105,403,60,9,283,284,210,27,28,182,139,171,22,44,440,645,639,446,447,448,449,450,451,452,453,426,454,460,405,457,252,462,62,110,831,832,130,655,11,675,114,753,683,20,186,128,368,455,692,46,108,151,178,691,155,68,156,72,18,30,12,29,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,98,99,100,274,481,534,548,14,15,84,16,113,656,657,658,801,55,116,537,545,530,69,122,466,486,488,90,123,124,463,654,465,80,126,127,45,491,492,493,693,694,754,140,141,25,117,138,458,547,542,412,413,787,406,129,246,247,650,651,4,498,487,499,145,390,226,500,461,464,224,490,838,809,154,47,38,501,502,503,504,474,674,111,143,505,427,61,546,540,223,196,350,172,166,167,173,227,475,241,713,408,795,796,797,386,387,526,527,190,514,515,731,732,192,642,705,706,707,518,82,401,402,220,221,529,295,396,531,532,533,535,536,538,539,541,543,222,544,816,550,133,378,119,230,553,554,555,17,165,91,229,682,556,415,416,551,24,153,232,392,239,684,104,558,459,557,441,695,696,240,559,37,242,261,245,561,254,562,257,685,565,686,566,248,699,149,251,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1], [(2,-22469747277488561233711412674757202748585969921971954724385957831489346755247942938691525570823084447947582066367107426771932010710537922869047276838657358485261568138095069340773138656793373043740418973585202863588706893842092182697445863865587681367224448413605033586943459872931694204992287659799142547400797747154731902366092410422313215698575058528805485340290709081763551813829039725172495912690346295595849610336900858309941963315224150154639719569971317994935075407574405493861650507195123153867413305212643020550839449190803602673229415707084185574812486800759112843883716531354890684122917828194460218493660726755710219013954067600185102227548001813939683850525507926432), (1,-650411057420398873035066559981015436277972027450213645576946352235735424706553533896140020212267933883940029866908916169171579813959953038735570920988778663723708131111410505611002064786757749620857621806426669069596043559634901789414511093159711980200249210576349975603360871508349722639412691856736531653572923331831336446105796783052430161432953275831528966780659279531438829336135396498214168496921066988271435564615410495173839813287317294517092081190627379608782277378943193950316026988058889451609456287500658501412253612795829313432715366020605014293760767191265341016151683701387676253514243209703259356117086415511541718768957446900604638610311622759233423397943626976), (0,555268441730348886645484311443726484461309520931799721690093610838730162245110954275783991350902744785562516005856166452232401040709767986360462769451371042913785848569700805884521238990150390339484020893585970150542509433581728160627845587902520895883808654702791686458477850830972677170133011210261290469198814778148110533871297545491358477105933738971244329796885763947748493473213949795443358892354045038155003255024534102759522758975662241606794927555770589949640735878236730777858445262922702924389027213613765726771580685697412562909970374543582159164361865331038428627139202286158551632576640228582814516444636594113130900406382170574068920517479934539106089842557948975)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow1, specialRow3, specialRow526, specialRow1147, specialRow4, specialRow6, specialRow7, specialRow8, specialRow1237, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow15, specialRow1631, specialRow16, specialRow17, specialRow19, specialRow21, specialRow22, specialRow2010, specialRow2011, specialRow767, specialRow638, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow38, specialRow368, specialRow1151, specialRow44, specialRow2016, specialRow533, specialRow996, specialRow2225, specialRow46, specialRow47, specialRow946, specialRow49, specialRow1240, specialRow371, specialRow52, specialRow535, specialRow770, specialRow56, specialRow373, specialRow2226, specialRow59, specialRow375, specialRow896, specialRow2093, specialRow376, specialRow61, specialRow538, specialRow63, specialRow1717, specialRow378, specialRow845, specialRow2132, specialRow2022, specialRow2023, specialRow67, specialRow380, specialRow68, specialRow382, specialRow69, specialRow846, specialRow541, specialRow72, specialRow384, specialRow1154, specialRow74, specialRow386, specialRow713, specialRow75, specialRow2028, specialRow545, specialRow2030, specialRow76, specialRow77, specialRow78, specialRow2031, specialRow715, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow2256, specialRow389, specialRow83, specialRow774, specialRow2195, specialRow89, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow552, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow106, specialRow107, specialRow109, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow120, specialRow401, specialRow556, specialRow1377, specialRow2040, specialRow130, specialRow650, specialRow2170, specialRow410, specialRow2097, specialRow134, specialRow2257, specialRow1000, specialRow1001, specialRow654, specialRow565, specialRow1002, specialRow146, specialRow417, specialRow418, specialRow567, specialRow568, specialRow1833, specialRow1535, specialRow420, specialRow154, specialRow156, specialRow658, specialRow2258, specialRow2231, specialRow1425, specialRow428, specialRow574, specialRow163, specialRow434, specialRow2138, specialRow165, specialRow436, specialRow437, specialRow440, specialRow577, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow169, specialRow663, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow906, specialRow1160, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow184, specialRow726, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow191, specialRow192, specialRow668, specialRow582, specialRow458, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow1957, specialRow465, specialRow466, specialRow198, specialRow1005, specialRow1161, specialRow730, specialRow467, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow471, specialRow2259, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow594, specialRow2260, specialRow2261, specialRow597, specialRow2262, specialRow2263, specialRow2264, specialRow2265, specialRow2266, specialRow2267, specialRow2268, specialRow605, specialRow2269, specialRow2270, specialRow2271, specialRow2272, specialRow2273, specialRow2274, specialRow2275, specialRow613, specialRow2276, specialRow2277, specialRow2278, specialRow2075, specialRow2279, specialRow618, specialRow2280, specialRow2281, specialRow2282, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow318, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow515, specialRow333, specialRow517, specialRow334, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow2283, specialRow343, specialRow520, specialRow344, specialRow521, specialRow759, specialRow626, specialRow524, specialRow628, specialRow629]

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

end MartonPFR.Certificate.Klbranch54.R5
