import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch19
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
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special52
import MartonPFR.ResolvedData.Special53

open Convexity

namespace MartonPFR.Certificate.Klbranch19.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,60,22,44,91,7,8,98,119,643,17,12,18,142,50,85,3,792,93,81,96,436,70,19,5,135,229,30,111,105,275,403,24,15,25,9,283,284,210,26,27,28,29,182,139,171,440,645,639,446,447,448,449,450,451,405,457,458,459,453,460,252,454,239,62,110,396,462,561,557,536,538,799,97,800,186,368,46,108,151,178,691,130,160,155,68,156,72,73,452,426,539,534,541,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,102,66,103,542,47,699,501,646,112,4,498,490,14,84,16,113,114,55,116,537,545,69,122,786,61,427,274,540,481,463,654,465,80,126,127,547,532,45,491,492,493,129,693,466,694,131,132,64,133,140,141,117,138,548,412,413,145,390,226,500,461,464,224,154,230,38,502,503,486,504,158,505,144,143,546,499,223,20,196,350,165,166,675,683,172,173,174,175,176,177,37,508,474,475,49,227,90,509,510,526,527,190,514,515,193,194,195,519,681,518,520,778,779,389,391,392,393,401,402,220,221,529,530,295,692,531,533,535,488,543,222,544,167,550,655,408,556,551,516,517,553,554,555,153,232,82,415,416,684,558,441,695,696,559,685,240,697,698,242,261,254,562,257,565,686,104,566,248,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,136,255,245,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2], [(2,-41972491480361006608970799793483651891161620635075202200976821244589883200223351382850087662216956777055058432350325218720374408125436834802175534007207686416838026009626704090296253948620604301996567412445921497691506413528951715811225026153636938637721306684829296555605896378072564670066939532757172474063531127016531278847304605337107248202016503464953370287298970684094174096407480826351303133785478093226241123356110159870551915476857888142688857958575834528909695719565988707333498007926917417999525245747819248221815078635352315667803873549808840445207302931173235023609559306264758071901029598497097541834470550691911518574427966409728558601327012296479994922338765880048119595475600), (1,-9500773636551221863366315602632656425865093847883062602447810943355474180277945143228981665682789089120174381137190596634345360965448481077051034886147474073852399321057602088889338235890208811453656043244929270358519859989457866558273172776505862119748301500827034870790075116171101766319741250718004217981842590660179475885377438833065541812430926843054569853787386695033513087337926913935759395944366280664150324421055381055285790239816187140229722451525677053093351357694788990251361699855587170850155931330381526998023634787170642051353391651232263548049521931613883634972946956601890953910340004949026546700442968493554625487271613944318057147655081598761637006437925580877080501446372), (0,4508787842805496640507607403543727272835984611565603473861104438131113347039670748897384252095617742266760391975767244876060508482692427788476918747399366457381467973461547153354023213750308138675242634161223724039455096625170581082794775674764730761429013464905622276598396696946371267087338082003554220089509441190673261443673199582220243112015995940296431787540272439474988812125798927811972011801068047028594336973511290346636462760398873510453377923747665922856289558171266664162047466991748460371804342303219587894403983412688466765876065916318812825641143675101867317029385807506266626412213441635729927944767005323194675003382881405579975949045863022626682109539296376095262547448125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1235, specialRow1236, specialRow351, specialRow3, specialRow526, specialRow527, specialRow1147, specialRow4, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow1237, specialRow356, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow1238, specialRow836, specialRow21, specialRow22, specialRow943, specialRow709, specialRow26, specialRow364, specialRow837, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow1239, specialRow35, specialRow531, specialRow367, specialRow892, specialRow42, specialRow1152, specialRow840, specialRow44, specialRow533, specialRow996, specialRow46, specialRow47, specialRow369, specialRow841, specialRow1240, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow56, specialRow373, specialRow895, specialRow59, specialRow61, specialRow63, specialRow378, specialRow845, specialRow67, specialRow1241, specialRow380, specialRow539, specialRow68, specialRow540, specialRow1242, specialRow69, specialRow846, specialRow541, specialRow72, specialRow73, specialRow542, specialRow384, specialRow74, specialRow712, specialRow643, specialRow899, specialRow386, specialRow544, specialRow387, specialRow76, specialRow77, specialRow715, specialRow547, specialRow82, specialRow951, specialRow716, specialRow717, specialRow390, specialRow548, specialRow391, specialRow85, specialRow774, specialRow86, specialRow392, specialRow91, specialRow395, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow111, specialRow398, specialRow114, specialRow117, specialRow648, specialRow120, specialRow399, specialRow401, specialRow720, specialRow554, specialRow402, specialRow557, specialRow1243, specialRow403, specialRow404, specialRow406, specialRow1199, specialRow1244, specialRow1200, specialRow132, specialRow410, specialRow412, specialRow414, specialRow562, specialRow140, specialRow564, specialRow788, specialRow420, specialRow423, specialRow156, specialRow658, specialRow571, specialRow425, specialRow430, specialRow959, specialRow724, specialRow574, specialRow163, specialRow164, specialRow166, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow167, specialRow442, specialRow446, specialRow794, specialRow170, specialRow665, specialRow172, specialRow173, specialRow725, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow183, specialRow1202, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow459, specialRow463, specialRow196, specialRow197, specialRow1203, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow800, specialRow801, specialRow593, specialRow1245, specialRow1246, specialRow1247, specialRow1248, specialRow1249, specialRow1250, specialRow1251, specialRow1252, specialRow1253, specialRow1254, specialRow1255, specialRow1256, specialRow1257, specialRow1258, specialRow1259, specialRow1260, specialRow1261, specialRow1262, specialRow1263, specialRow1264, specialRow1265, specialRow1266, specialRow1267, specialRow298, specialRow1268, specialRow1269, specialRow1270, specialRow1271, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1272, specialRow1273, specialRow1274, specialRow1275, specialRow1276]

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

end MartonPFR.Certificate.Klbranch19.R5
