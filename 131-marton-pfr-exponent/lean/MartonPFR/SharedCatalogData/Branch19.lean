import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch19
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common51
import MartonPFR.ResolvedData.Common52

open Convexity

namespace MartonPFR.Certificate.Branch19.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,119,96,643,7,8,17,12,18,142,50,85,19,5,135,105,275,403,60,9,283,284,210,26,27,28,182,139,171,22,44,440,526,30,700,645,639,446,447,448,452,453,426,454,405,457,458,459,239,98,460,252,462,62,110,701,518,274,61,536,533,561,557,538,461,463,464,465,294,130,295,655,3,11,675,114,753,683,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,29,73,451,450,539,541,35,471,120,86,473,88,47,394,227,395,478,477,39,480,124,380,381,382,476,479,101,102,66,103,100,4,498,481,699,501,646,14,15,84,16,113,57,55,59,116,537,545,530,69,122,490,81,80,93,126,127,449,532,45,491,492,493,455,692,693,466,694,131,132,406,64,133,656,754,158,90,487,140,141,25,117,138,412,413,111,143,144,129,499,49,145,390,226,500,154,91,157,38,502,503,486,504,505,427,546,540,547,534,223,196,350,165,166,172,173,174,175,176,177,37,508,474,475,509,510,703,704,123,514,515,729,730,213,181,516,517,665,666,667,521,392,393,401,402,220,221,527,529,396,531,535,488,542,543,222,544,548,167,550,681,408,193,194,195,556,230,553,554,555,551,229,244,679,680,147,71,24,153,232,82,708,104,709,520,415,416,684,558,441,695,696,242,261,559,254,562,257,685,565,686,566,256,149,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], [(2,-2510909101570041616020222373007882626226889913527423307436524643917794856064849361499759792510194735180204354452178431498888970343326541079802931555378121221708056206214436522210003743771946402869977882801671036836438467247095342682835788006126946913515878368960783915990133844957807311412911613786128562715883037904900852544448389740734515530655127108978455026212641945049084270227054360919113152644482251342839808566303315453851758577605835368049335400586806880242366958484420433960756950170007031432568563560180259054124682915784877721360190544542600189267516635603122909336648747734015725429011656623614797602582111059272073651328471749023833067614832953488906727747616654614597075218396463687528582215072198065432013454267558161041144136008), (1,-568362349751119788539101043646664216159137361935722281294402403781909526074570978738533371861920566392488955354882326908325658302782246830743129590924819345561294364038809423285900895491467508215405130787911772460233876581510561861889567487657398931789219090563773096445775308277956260936047595531157371798045660620659546583432880860113234474649641504305694518407966303944868085669909943219558728758512434995982224133103423648894456947893007780376047174560238473729012336545627012257834663294400799559644404756735614749026295056279853083408538674611659408910734472791529412094006788340665530831438561628501443551425495646577098579323991267849133043815708128571558334213163067163381090350655493906008477587428904319502526218246910373127865808445), (0,268659151283684704766296010711590750524150075639085183875504699376493341810023439418515575969122930169247406064859692024787866850027225505000927349193469356850429377406475507431068539684860930591639803558588758433352352687433010910368805532617607031847773445029380173725712127105096715412257479603042227955267431138082300755496875156120497170104307343322038551682938218363517983526385224024391179476327161716631196012992582152021778767205784852181835942841993123012856038471759719316850017957593664886966832620730394445698130835485674272747820048371067089848765270892750124831133833282146117702740365375608254150912794004337041713675357608738557731660459708514947513105055486569273471661145159969967382298377313197616784766487195688404824137500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1125, commonRow365, commonRow3, commonRow4, commonRow368, commonRow370, commonRow8, commonRow538, commonRow1179, commonRow372, commonRow629, commonRow9, commonRow10, commonRow377, commonRow12, commonRow378, commonRow379, commonRow698, commonRow15, commonRow381, commonRow18, commonRow631, commonRow1047, commonRow827, commonRow19, commonRow20, commonRow1216, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow389, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow763, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow398, commonRow44, commonRow919, commonRow45, commonRow544, commonRow545, commonRow875, commonRow546, commonRow46, commonRow1217, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow832, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow67, commonRow68, commonRow770, commonRow70, commonRow924, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow551, commonRow413, commonRow77, commonRow639, commonRow417, commonRow80, commonRow834, commonRow773, commonRow553, commonRow418, commonRow83, commonRow87, commonRow423, commonRow89, commonRow91, commonRow93, commonRow557, commonRow96, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow558, commonRow117, commonRow435, commonRow1218, commonRow119, commonRow777, commonRow560, commonRow778, commonRow122, commonRow1054, commonRow1219, commonRow126, commonRow972, commonRow1220, commonRow644, commonRow128, commonRow443, commonRow444, commonRow706, commonRow133, commonRow1055, commonRow563, commonRow137, commonRow138, commonRow139, commonRow140, commonRow565, commonRow708, commonRow1056, commonRow647, commonRow929, commonRow1221, commonRow838, commonRow451, commonRow150, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow159, commonRow160, commonRow651, commonRow652, commonRow653, commonRow786, commonRow717, commonRow456, commonRow168, commonRow169, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow656, commonRow575, commonRow1013, commonRow657, commonRow186, commonRow187, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow577, commonRow199, commonRow463, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow579, commonRow659, commonRow580, commonRow582, commonRow208, commonRow209, commonRow791, commonRow211, commonRow584, commonRow723, commonRow724, commonRow1222, commonRow1061, commonRow725, commonRow1223, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1224, commonRow1225, commonRow1226, commonRow1227, commonRow1228, commonRow1229, commonRow1230, commonRow1231, commonRow1232, commonRow1233, commonRow1234, commonRow1235, commonRow1236, commonRow1237, commonRow1238, commonRow1239, commonRow1240, commonRow1241, commonRow1242, commonRow1243, commonRow1244, commonRow1245, commonRow1246, commonRow510, commonRow1247, commonRow1248, commonRow1249, commonRow1250, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1171, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1251, commonRow1252, commonRow1253, commonRow1254, commonRow1255]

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

end MartonPFR.Certificate.Branch19.R5
