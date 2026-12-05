import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch44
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
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special78
import MartonPFR.ResolvedData.Special79
import MartonPFR.ResolvedData.Special80
import MartonPFR.ResolvedData.Special81

open Convexity

namespace MartonPFR.Certificate.Klbranch44.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,17,12,18,9,19,130,22,190,142,50,85,643,119,96,71,68,69,229,30,111,5,105,275,403,60,24,15,25,283,284,210,27,28,3,437,438,439,645,639,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,462,561,557,536,538,61,427,537,540,461,463,464,465,294,295,655,11,675,114,753,683,186,135,368,455,692,46,108,151,178,691,155,70,156,72,29,73,539,542,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,98,100,47,699,501,646,91,112,14,84,16,113,57,55,59,116,545,122,90,45,466,486,487,488,123,124,490,274,481,81,80,93,126,127,532,491,492,493,129,693,694,656,754,62,546,110,4,498,139,140,141,117,138,412,413,143,144,227,49,145,390,226,500,154,38,502,503,504,158,505,533,547,534,541,20,196,350,535,165,166,171,172,173,37,508,474,475,509,510,408,386,387,514,515,518,657,801,778,779,553,554,407,392,393,82,401,402,220,221,529,530,499,396,543,222,544,548,167,550,523,525,780,781,551,230,681,792,208,153,232,556,555,415,416,684,441,695,696,559,242,261,254,562,257,685,563,558,565,686,566,256,248,251,531,584,603,570,578,598,609,571,579,445,593,594,597,585,588,587,595,596,574,575,599,600,591,592,601,602,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-37747742848652085735424949855858870009832222611141618170070445286635438890503874883712585687472759210063456879671641035501363112628489166899180039853708164740490447223185497935987866065629659219140036713998933135508011946263519724466424501729793979254743268662062190630779187312486904216958695483401396077204171685614761842233175800649448063079191693798808928306976179411863461354538636945487657507882813685193354492562921235464650686373278489476373815172320316627590253842926436869841223048002466259804422742124511832262118743674087224854335084411146811902337134761538790565213229403387965603930232046773724969499159242406063682263462343947560286136145437320362471121904), (1,-36821575902441823432120792676328078008337013458982341033686382367468401367877169495244391346029796025432670917612394226071898283871224539192921622865962071272561299617913984648797629368406800802310931906926245989061263506397695134933869857296702634792904217409447504298778215302106905629597060837719140264447508419831049243927495908051480510455764981086799053581938723658212965323633042478648872879691392270143999512036050812769248399816446656441431813815985768108198331601709134412674869856501111506690673642149155342445474259791368665141866913125011737701736364916830633207144843323340424290691051733632609077488353418463443537286503726773332607339429673853738040408307), (0,6496746987246209661703754825663381174885060383879237691353094702284471463495198606202737599840220031743957838122678461674278050356638028987875088911223565975385270939881884068906753155117190243553755306592241383433943769447330699780134831820371595477754912045559500688247212377919341820742684875579090023903946580174079794765356333741138853690624219499449839688546149792407944825809482504138657828058110924024110828023637615611100898155954361385303461714534855385229336989857937741270289382525395013513566196962700973686252752553900408463866003001564688058449308486736713166440432655868250873682702744271928700850770878568606330181973061388465958676007671496738985676250)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1, specialRow835, specialRow351, specialRow2, specialRow633, specialRow3, specialRow527, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow9, specialRow357, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow359, specialRow21, specialRow943, specialRow1756, specialRow1489, specialRow23, specialRow24, specialRow767, specialRow768, specialRow639, specialRow364, specialRow29, specialRow30, specialRow838, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow42, specialRow1152, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow48, specialRow49, specialRow534, specialRow841, specialRow51, specialRow371, specialRow998, specialRow52, specialRow641, specialRow535, specialRow770, specialRow842, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow383, specialRow847, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow384, specialRow1934, specialRow74, specialRow643, specialRow386, specialRow544, specialRow75, specialRow387, specialRow644, specialRow76, specialRow77, specialRow78, specialRow81, specialRow82, specialRow951, specialRow548, specialRow391, specialRow774, specialRow1935, specialRow86, specialRow87, specialRow89, specialRow91, specialRow394, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow98, specialRow105, specialRow107, specialRow111, specialRow398, specialRow112, specialRow114, specialRow118, specialRow119, specialRow648, specialRow120, specialRow401, specialRow554, specialRow123, specialRow127, specialRow130, specialRow404, specialRow650, specialRow406, specialRow132, specialRow782, specialRow133, specialRow136, specialRow138, specialRow1936, specialRow562, specialRow142, specialRow788, specialRow655, specialRow420, specialRow154, specialRow423, specialRow156, specialRow158, specialRow161, specialRow427, specialRow959, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow438, specialRow577, specialRow578, specialRow442, specialRow445, specialRow446, specialRow169, specialRow170, specialRow665, specialRow172, specialRow173, specialRow906, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow182, specialRow185, specialRow187, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow194, specialRow582, specialRow729, specialRow797, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1836, specialRow1161, specialRow218, specialRow1937, specialRow1801, specialRow1877, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1837, specialRow1569, specialRow1878, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1879, specialRow1938, specialRow1939, specialRow1882, specialRow1940, specialRow1884, specialRow1941, specialRow1886, specialRow1942, specialRow1943, specialRow1889, specialRow1944, specialRow1945, specialRow1892, specialRow1946, specialRow1894, specialRow1947, specialRow1948, specialRow1897, specialRow1949, specialRow1950, specialRow1900, specialRow298, specialRow1951, specialRow1902, specialRow1952, specialRow1953, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625]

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

end MartonPFR.Certificate.Klbranch44.R5
