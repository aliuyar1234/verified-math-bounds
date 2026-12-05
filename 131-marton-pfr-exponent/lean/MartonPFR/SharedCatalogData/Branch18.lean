import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch18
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
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50

open Convexity

namespace MartonPFR.Certificate.Branch18.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,119,96,643,7,8,98,102,104,44,528,527,526,142,50,85,105,275,379,3,26,71,68,69,139,171,172,229,30,111,19,9,283,284,210,27,28,182,22,440,700,60,645,639,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,454,239,462,62,110,701,518,274,61,536,533,561,557,538,461,463,464,465,20,186,128,368,5,224,46,108,151,178,691,155,70,156,72,18,12,29,73,539,541,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,66,103,4,498,481,699,37,646,508,47,501,57,55,114,59,116,537,545,530,122,90,45,466,486,487,488,490,81,80,93,126,127,532,491,492,493,693,694,132,158,130,140,141,25,117,138,412,403,413,143,144,84,14,165,752,499,227,49,129,145,390,226,500,15,154,91,157,503,504,135,505,427,546,540,547,534,223,196,350,675,683,166,702,167,173,38,502,474,475,509,510,703,704,514,515,729,730,516,517,6,181,721,722,665,666,667,455,521,392,393,401,402,220,221,529,295,692,396,531,535,542,543,222,544,548,550,655,408,193,194,195,556,553,554,555,230,720,17,551,113,24,153,232,82,708,709,520,415,416,684,558,441,695,696,685,240,697,698,242,261,559,562,257,136,565,686,566,256,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,245,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-191821223102775535073124323177652907015944664626774100602479088399326516154021210208042091008791219664621148829099326850584111447551242095377981128294077372828878383942746025658478030826119267895318996724444302121935055244294688070691687306223646771240493922808822875507407132940663552376348630673918561509983749577213747160999345497550767004177043236038405996334156512858394649157786312743104839176739530687651885180257365409032951946526847931908881271768293355001838675860459526496959819659113264003787295757439518281708075867051726422518844860613964085603391438950524277613962512816138989888853875699272458176110605715152231058565228054518643837052564404720616126147577303883008198954454318398083251790771672076212850), (1,-41198966649517230575596802444098832058559798610744427011652948214783953189684767865271270215679152593568621757198984537229770573991582222244096617646560669447645627945596794284689717760754073855075703164307252141296711552931349214098624761070226908944836622793890961252243021910207929615827947075806615249215936340264863761848768166148329455420217497778108214733926982989696232979645780624001300326598642483965799797994460620595335206065274744963261864402690018487801990524397952821326547861796605951985893059308194819755101124352134118099840451735763747433130679983678160138815442864436003501407794935777652242087274937776571192900837581241540046001923692791759140222581476052549049354801464132275688131198294823749687), (0,19970650028608353356997563656113343922843613257826161094475663996839053022517789511848316142890122446388193636551870105472360655092295901074404371227246369807945936392367200067682638182381506808353739149957174849834160145221037372522062787841978747067076463441648397783425827769523758520566166733586110162851052473896283208013154715194527336268262140661148970994408131780485397505000546410072942233307563681659559861240044360331669279057616379263356358469997147165027452036067303806593912136547756220672423418046833754735896355720971013657296858029671730047655483644282771990025843006993213908385114654949299471916267669534861849015152802691524236545726621534771972911239143407999013727239260429186127395344515293055625)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1125, commonRow2, commonRow761, commonRow3, commonRow1126, commonRow4, commonRow918, commonRow369, commonRow8, commonRow538, commonRow1179, commonRow372, commonRow629, commonRow1180, commonRow9, commonRow10, commonRow11, commonRow377, commonRow378, commonRow379, commonRow15, commonRow540, commonRow630, commonRow381, commonRow18, commonRow631, commonRow1047, commonRow827, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow1181, commonRow35, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow395, commonRow398, commonRow44, commonRow919, commonRow45, commonRow545, commonRow546, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1182, commonRow58, commonRow769, commonRow1183, commonRow60, commonRow62, commonRow549, commonRow64, commonRow922, commonRow66, commonRow67, commonRow68, commonRow770, commonRow70, commonRow550, commonRow71, commonRow638, commonRow1133, commonRow73, commonRow1050, commonRow74, commonRow409, commonRow412, commonRow551, commonRow413, commonRow77, commonRow639, commonRow80, commonRow834, commonRow418, commonRow554, commonRow774, commonRow555, commonRow83, commonRow87, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow96, commonRow926, commonRow776, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow117, commonRow435, commonRow119, commonRow122, commonRow124, commonRow126, commonRow972, commonRow644, commonRow129, commonRow443, commonRow444, commonRow779, commonRow132, commonRow133, commonRow1055, commonRow563, commonRow137, commonRow708, commonRow1056, commonRow1138, commonRow929, commonRow780, commonRow1184, commonRow838, commonRow451, commonRow150, commonRow152, commonRow975, commonRow154, commonRow155, commonRow783, commonRow159, commonRow160, commonRow651, commonRow653, commonRow717, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow656, commonRow574, commonRow575, commonRow657, commonRow186, commonRow187, commonRow188, commonRow191, commonRow192, commonRow194, commonRow196, commonRow197, commonRow198, commonRow577, commonRow199, commonRow463, commonRow1141, commonRow578, commonRow840, commonRow787, commonRow465, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow582, commonRow209, commonRow211, commonRow215, commonRow724, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow1185, commonRow1186, commonRow1187, commonRow1188, commonRow1189, commonRow1190, commonRow1191, commonRow1192, commonRow1193, commonRow1194, commonRow1195, commonRow1196, commonRow1197, commonRow1198, commonRow1199, commonRow1200, commonRow1201, commonRow1202, commonRow1203, commonRow1204, commonRow1205, commonRow1206, commonRow1207, commonRow1208, commonRow1209, commonRow1210, commonRow1211, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1212, commonRow1213, commonRow1214, commonRow1177, commonRow1178, commonRow1215]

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

end MartonPFR.Certificate.Branch18.R5
