import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch10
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
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special36

open Convexity

namespace MartonPFR.Certificate.Klbranch10.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,84,14,165,66,3,142,50,85,792,93,81,19,5,135,71,68,69,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,29,18,30,22,440,700,645,639,443,444,445,446,447,448,405,457,458,459,453,460,252,452,454,239,62,110,396,462,701,518,461,463,464,465,186,368,46,108,151,178,691,130,160,155,70,156,72,12,73,451,539,542,426,450,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,103,4,498,490,16,113,114,55,116,98,119,719,720,122,90,123,124,139,171,182,786,61,427,274,540,481,80,126,127,45,491,492,493,129,693,466,694,487,546,535,140,141,117,138,412,413,111,143,144,752,47,227,49,145,390,226,500,224,154,557,558,561,544,538,38,501,502,503,486,504,158,655,656,657,658,659,505,533,449,547,534,499,223,20,196,350,675,683,172,166,173,37,508,474,475,509,510,408,682,703,704,514,515,181,519,455,521,7,392,393,82,723,724,725,401,402,220,221,529,530,295,692,531,532,536,537,488,543,222,545,548,167,550,681,551,553,554,555,230,91,17,556,153,232,229,708,709,520,246,650,415,416,684,441,695,696,559,242,261,11,245,562,257,685,565,686,566,149,248,699,251,568,569,570,571,572,573,574,575,782,632,631,583,584,585,586,587,588,578,579,593,594,595,596,597,598,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1], [(2,-8035503534754862523727390229098900218136951902268667398905954710366299050059719451693658344699162138255543008411535677482642991355074471388832641535476659860645052138510157406596768497898707280087800375462758518609218610969578024927824355729338441936220843034961262236274927867608169871578701944925108418902137670581859101067174404563975573060690923405273899149250519360025693287426959051180470547208270761033323405157021389593966429902540704830266972425925507202278347806633624995178426328895282769815664094655546644793951445021573870065762005163829870978837089076982395004070398649706511240581087599049358754821055754213500296236096366312212743881234618470141947230174130791764123594217308590371313528), (1,-642793367833730150913631967083450804570027159002751204641431472888072704793406306432911131621764398230377356551546466281272937144141097038594485377001213766106733889007997684244879731811533037591885622002708514738472079849911221146151024579933722791993351064288534966838154919912147595921285947195715704035824825955801518832471071499606702387173256158508576850617111792265120684974056038866731241938503759504087090970688821548010575426230432564540608504416531054930763859033252939584546766398152096033716767617454394325036010927605420096567815422601879659811516704736661711423939353686243117366173835953138909612085363374878733274618290464316662631839669382108686211336699105958481773980523947711296728), (0,450766145820584153259387848820780780254847898233210458010924777994424607842153781105368607860905151676943049589262411422028102113590169749821997462434270092110733968544303262179606925479847337777120160537533544090217674310095780838381128659741766532215718180871944380868927014621390677829125182063301486573430712915697565410933101110869524324832084809602346760549425124836210599356273268344319929466656519451175682503801305695829783192277338768832490229734424988535644169363724641185632819556260844023994789913465894373204858083504226590722178233960641520454262047472488469504092128472252177310419778523834157126827557151038467857009762109705913672632019115478621894880973468276125153944984940164978125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow835, specialRow765, specialRow3, specialRow526, specialRow4, specialRow5, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow529, specialRow357, specialRow11, specialRow12, specialRow13, specialRow16, specialRow18, specialRow19, specialRow359, specialRow637, specialRow836, specialRow21, specialRow530, specialRow23, specialRow26, specialRow364, specialRow837, specialRow29, specialRow30, specialRow838, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow840, specialRow44, specialRow533, specialRow45, specialRow46, specialRow47, specialRow49, specialRow369, specialRow841, specialRow371, specialRow52, specialRow641, specialRow535, specialRow771, specialRow842, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow772, specialRow642, specialRow63, specialRow845, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow381, specialRow69, specialRow383, specialRow846, specialRow847, specialRow541, specialRow72, specialRow542, specialRow384, specialRow74, specialRow643, specialRow386, specialRow544, specialRow75, specialRow76, specialRow77, specialRow79, specialRow848, specialRow547, specialRow81, specialRow82, specialRow389, specialRow84, specialRow548, specialRow391, specialRow718, specialRow89, specialRow90, specialRow849, specialRow91, specialRow395, specialRow549, specialRow93, specialRow94, specialRow95, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow99, specialRow100, specialRow104, specialRow105, specialRow397, specialRow107, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow119, specialRow648, specialRow120, specialRow401, specialRow555, specialRow850, specialRow404, specialRow406, specialRow408, specialRow651, specialRow851, specialRow410, specialRow133, specialRow135, specialRow137, specialRow852, specialRow412, specialRow783, specialRow563, specialRow564, specialRow143, specialRow565, specialRow567, specialRow786, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow424, specialRow572, specialRow159, specialRow573, specialRow429, specialRow432, specialRow574, specialRow163, specialRow164, specialRow165, specialRow436, specialRow166, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow442, specialRow446, specialRow170, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow184, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow582, specialRow583, specialRow195, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow465, specialRow199, specialRow798, specialRow203, specialRow204, specialRow207, specialRow208, specialRow209, specialRow211, specialRow854, specialRow212, specialRow215, specialRow855, specialRow216, specialRow217, specialRow467, specialRow468, specialRow220, specialRow221, specialRow222, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow857, specialRow858, specialRow859, specialRow860, specialRow861, specialRow862, specialRow863, specialRow864, specialRow865, specialRow866, specialRow867, specialRow868, specialRow869, specialRow870, specialRow871, specialRow872, specialRow873, specialRow874, specialRow875, specialRow876, specialRow877, specialRow878, specialRow879, specialRow298, specialRow880, specialRow881, specialRow882, specialRow883, specialRow697, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow621, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow884, specialRow885, specialRow886, specialRow834, specialRow887]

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

end MartonPFR.Certificate.Klbranch10.R5
