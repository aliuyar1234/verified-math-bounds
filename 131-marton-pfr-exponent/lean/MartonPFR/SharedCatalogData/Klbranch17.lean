import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch17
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

open Convexity

namespace MartonPFR.Certificate.Klbranch17.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,436,96,70,19,5,135,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,29,30,22,44,440,526,700,645,639,446,447,448,452,453,426,405,457,451,449,458,459,460,252,450,462,62,110,701,518,461,463,464,465,294,130,295,655,3,11,675,114,753,683,186,368,224,108,101,808,809,46,151,178,691,155,68,156,72,73,539,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,102,66,103,98,99,100,534,548,47,699,501,646,111,91,112,14,84,16,113,57,55,59,116,537,545,69,122,466,486,488,90,45,487,123,124,61,427,274,540,481,490,81,80,93,126,127,547,532,491,492,493,129,693,694,131,132,406,64,133,656,754,4,546,498,139,140,141,117,138,412,413,143,144,787,158,227,49,145,390,226,500,154,557,558,561,544,538,38,502,503,504,505,533,499,223,20,196,350,165,166,171,172,167,173,174,175,176,177,37,508,474,475,509,510,682,514,515,213,181,519,681,665,666,667,455,521,7,392,393,82,401,402,220,221,527,529,530,692,396,531,535,536,542,543,222,550,119,230,553,554,555,229,389,386,391,387,551,556,246,650,6,153,232,642,708,104,709,520,408,415,416,239,454,684,441,695,696,559,242,261,254,562,257,685,565,686,566,256,248,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1], [(2,-1373676417693343843854753536937256049552436265405092067805766127815906415250402377728755307310259710059648347374742266157782231966632633008469454669092838318340436966425705234764822165450387294711660071685547113976671151068366052065874664026954170016153347064433850307006243201597047783988684530607925301092607835821915967917065608343291751094584992610929543030530648784169746548321994565129894542217909831811493670640059194221892990064487732702411741074547560136002257851719659228192359308383048723617659345838877326693677102089474760277163928559390573147425608435895768387409665951626198457211563942084083462018817261445941783037225238709141263887023010775150253902385544899624899701542121624012741841432), (1,-283158158443842137775490338628468556921357375103819849425059658675452767273298839981948239849959219388246606780252462294865226036722575670885802521769821917887528276056889637745257888791085534322100233006823271234123172945823539023775506576533607043608280656714300343863438980971873040244044904349000953967882361761901899373593041567117974793818435624461101138750993185520114065088081176481798688940749448687097104721135399896287248640660779465215788672559040064585634898209644775660445938296810801757021642910354677565194371560571991301114316403620271505597168387498377947311914395908194689211797679961783043385432729836297617994857354927991871643109481808264997206804946562029198757533872725697444876931), (0,140425301592327355418793109407586819383481734599310188726315001331073374874189566683724345304054747916881925196522684601179771490726104175008281600376281027458676012906626960793057802260688382743158041961220609197459333433842412020826840112629867742338071533129288618197601864415354945311515455764731631248366302268034955264141497421069096072656769661213084153358181095015044729971586452361703257817587989336605737433957802008766418341897010692505647726382963274734927824278310256234507021290454286407273709172490298550314718946849257370217979955368417163884897528917319025807026946052617443515703889813494443483935926479336319651056676647657622861936024569545701690436655196498165364142616974830761516875)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow1147, specialRow4, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow529, specialRow1148, specialRow357, specialRow13, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow21, specialRow22, specialRow530, specialRow23, specialRow24, specialRow767, specialRow26, specialRow27, specialRow1149, specialRow364, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow368, specialRow42, specialRow1151, specialRow1152, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow946, specialRow48, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow536, specialRow53, specialRow54, specialRow770, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow375, specialRow1153, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow847, specialRow541, specialRow72, specialRow73, specialRow384, specialRow1154, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow387, specialRow644, specialRow76, specialRow77, specialRow79, specialRow81, specialRow82, specialRow951, specialRow716, specialRow773, specialRow548, specialRow391, specialRow85, specialRow1116, specialRow89, specialRow90, specialRow849, specialRow91, specialRow394, specialRow549, specialRow94, specialRow95, specialRow775, specialRow96, specialRow97, specialRow776, specialRow553, specialRow98, specialRow99, specialRow103, specialRow104, specialRow105, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow120, specialRow401, specialRow720, specialRow555, specialRow650, specialRow406, specialRow409, specialRow1155, specialRow410, specialRow133, specialRow1001, specialRow1117, specialRow414, specialRow1118, specialRow140, specialRow564, specialRow565, specialRow902, specialRow566, specialRow1156, specialRow1157, specialRow569, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow426, specialRow572, specialRow791, specialRow1158, specialRow573, specialRow959, specialRow724, specialRow431, specialRow432, specialRow574, specialRow163, specialRow164, specialRow434, specialRow1159, specialRow435, specialRow165, specialRow436, specialRow437, specialRow438, specialRow575, specialRow440, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow445, specialRow170, specialRow665, specialRow172, specialRow173, specialRow1160, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow182, specialRow183, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow195, specialRow463, specialRow584, specialRow196, specialRow197, specialRow1005, specialRow1161, specialRow799, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1162, specialRow1163, specialRow1164, specialRow1165, specialRow1166, specialRow1167, specialRow1168, specialRow1169, specialRow1170, specialRow1171, specialRow1172, specialRow1173, specialRow1174, specialRow1175, specialRow1176, specialRow1177, specialRow1178, specialRow1179, specialRow1180, specialRow1181, specialRow1182, specialRow1183, specialRow1184, specialRow298, specialRow1185, specialRow1186, specialRow1187, specialRow1188, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1193, specialRow1194, specialRow1195, specialRow1196, specialRow1197]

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

end MartonPFR.Certificate.Klbranch17.R5
