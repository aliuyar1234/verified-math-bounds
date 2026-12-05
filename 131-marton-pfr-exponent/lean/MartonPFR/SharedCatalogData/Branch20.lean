import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch20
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
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common52
import MartonPFR.ResolvedData.Common53

open Convexity

namespace MartonPFR.Certificate.Branch20.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,4,5,6,7,8,102,104,44,528,527,526,17,12,18,142,50,85,726,727,643,119,96,436,70,19,135,229,30,111,105,275,403,60,9,283,284,210,26,27,28,182,139,171,22,440,645,639,98,446,447,448,452,453,426,454,405,457,451,449,458,459,460,252,450,462,62,110,274,61,536,533,561,557,538,461,463,464,465,20,186,128,368,224,46,108,151,178,691,155,68,3,156,72,29,73,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,66,103,498,481,699,38,646,502,47,501,57,55,114,59,116,537,545,530,69,122,490,81,80,93,126,127,539,532,45,491,492,493,129,693,466,694,131,132,64,133,158,90,487,130,140,141,25,117,138,547,542,548,412,413,84,14,165,752,499,227,49,145,390,226,500,15,154,230,91,157,503,486,504,505,144,143,427,546,540,534,541,196,350,675,683,172,166,173,174,175,176,177,37,508,474,475,509,510,408,728,192,514,515,729,730,516,517,676,181,518,520,455,521,392,393,401,402,220,221,529,295,692,396,531,535,488,543,222,544,167,550,655,16,193,194,195,556,386,387,551,553,554,555,24,244,679,680,147,71,682,113,153,232,82,415,416,239,684,558,441,695,696,242,261,559,254,562,257,685,565,686,566,256,248,251,160,223,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], [(2,-4426511477697376898139313566939501992081047661505290788537482153680721780033444247980392081175282459032534845884800759430311987841607143754069652712419920648037942009424693691226200605091080234408821015483186811191085669402565832031181813163317151321835161822776012465535586157185246085803846548122064000283455944280789269490807246848160027411463506694253810889258499067554137567747751700881486394002598259990753794475070802921306385651545903753842032661710109108037030854341551081092226347388054187497200696222142068781388515000000754055658012959089100892561105569451522534078130500096750437347778369586669378551339565613644404003957295825602479636439695865846992701057304155406657249566050613353177260562884266167528540126396097782468258309711752), (1,-1048273035655906600127114491525899596299845294747789658324858901543773858773253850078882915992264936761330292788722308229242815814936840002763405669109625508201301117119135378973665257790265499450329011462845240562634699137339744836545144733825008018644415221721368730286009165145465936127976921686407782924210016282181252020378724293027316034336016271678604871472544067599562139620459663309188048106322221723911675452082867822478269548587044189493582967822947918134002247864550708159539221295929913991910989769275093321136532179636673420883030952715248245281245492895405079373554177483643033178220676718846651983103455908006189411016008129334131610759033215166617832760413815842952027678855712933563335949345783950956173436658424283111413833083721), (0,484312850728910392383036936611547815707383179311981810483230997421607246144732731940428094184624445653173790979764515466422720698447467515930670885738130445680255259067519770489007658019151884102725755914274813839399097651054447929166350548180409111730125703758886793805972718033737096139891065393865205970139413465044853813377350243235179964083936663793534905244591114650387038309761882235091395905728924489699598977984599847448410888466383313060169743721894469181521611325910563184379069130060360909567357191284664213166470562665981572484244963052782382943095601030366033767093318540538115174975651475884405341840102322369412768376258135226700296944256575599234953452751726734277494193819362701603507728858688744199940254839974951184818782662500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1256, commonRow761, commonRow365, commonRow3, commonRow826, commonRow4, commonRow367, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow1179, commonRow372, commonRow1180, commonRow9, commonRow376, commonRow10, commonRow377, commonRow12, commonRow378, commonRow14, commonRow379, commonRow15, commonRow540, commonRow381, commonRow18, commonRow1047, commonRow827, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow34, commonRow35, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow398, commonRow44, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow1182, commonRow58, commonRow769, commonRow60, commonRow62, commonRow402, commonRow549, commonRow64, commonRow923, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow551, commonRow413, commonRow77, commonRow416, commonRow833, commonRow80, commonRow834, commonRow773, commonRow418, commonRow1257, commonRow555, commonRow83, commonRow422, commonRow423, commonRow89, commonRow90, commonRow91, commonRow93, commonRow96, commonRow926, commonRow776, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow558, commonRow117, commonRow119, commonRow777, commonRow1258, commonRow1054, commonRow1259, commonRow126, commonRow835, commonRow972, commonRow439, commonRow440, commonRow443, commonRow444, commonRow1260, commonRow133, commonRow136, commonRow138, commonRow139, commonRow140, commonRow565, commonRow707, commonRow708, commonRow1056, commonRow143, commonRow566, commonRow929, commonRow1221, commonRow1184, commonRow838, commonRow149, commonRow451, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow159, commonRow160, commonRow784, commonRow652, commonRow786, commonRow456, commonRow168, commonRow169, commonRow170, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow183, commonRow458, commonRow657, commonRow186, commonRow187, commonRow191, commonRow192, commonRow194, commonRow658, commonRow195, commonRow196, commonRow462, commonRow197, commonRow198, commonRow577, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow581, commonRow209, commonRow211, commonRow584, commonRow215, commonRow724, commonRow661, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1261, commonRow1262, commonRow1263, commonRow1264, commonRow1265, commonRow1266, commonRow1267, commonRow1268, commonRow1269, commonRow1270, commonRow1271, commonRow1272, commonRow1273, commonRow1274, commonRow1275, commonRow1276, commonRow1277, commonRow1278, commonRow1279, commonRow1280, commonRow1281, commonRow1282, commonRow1283, commonRow510, commonRow1284, commonRow1285, commonRow1286, commonRow1287, commonRow1288, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow1171, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1289, commonRow1290, commonRow1291, commonRow1292]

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

end MartonPFR.Certificate.Branch20.R5
