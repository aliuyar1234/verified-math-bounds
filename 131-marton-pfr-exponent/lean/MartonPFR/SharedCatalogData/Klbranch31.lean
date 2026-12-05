import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch31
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
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67

open Convexity

namespace MartonPFR.Certificate.Klbranch31.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,102,104,44,528,527,526,142,50,85,643,119,96,71,68,69,5,105,275,403,60,19,9,283,284,210,26,28,8,29,18,30,22,440,645,639,446,447,448,449,450,451,452,453,426,405,457,460,252,462,20,186,128,368,224,561,531,135,427,546,155,70,156,72,12,73,539,534,541,35,471,120,86,473,88,478,477,39,480,124,294,380,381,382,476,479,101,66,103,98,100,274,481,47,699,501,646,111,91,112,62,4,535,110,498,490,14,15,84,16,113,537,545,122,77,761,762,547,45,491,492,493,108,129,693,466,694,64,133,90,487,130,139,140,141,25,117,138,412,413,143,144,557,558,544,499,145,390,226,500,154,538,38,502,503,486,504,158,80,505,61,533,540,196,350,165,166,173,37,508,474,46,475,49,227,509,510,408,520,514,515,721,722,6,455,521,7,519,392,393,175,770,401,402,220,221,529,530,295,692,396,532,536,488,542,543,222,548,167,550,518,131,132,386,387,551,178,230,516,517,553,554,555,24,17,682,415,416,232,229,681,684,695,696,459,559,458,242,261,254,257,565,566,248,461,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2], [(2,-11809856245842589548652340692727377471394671265602269604995207839038732115593433892616872772152177565607143565516273469992371617624874374108300882411656553508581363361531673148811915058928411275004683866865238977719977324865173953515516411921646786661258053389502871255666984189252534637007800010075969900885198229996175722229554106162370396352528627444923578186918391359549564317915166279027536420667370118657307456643618674407886323700995630064673970781839342018230258285786813602236733670546837733417189124771570604101341732421421178450112182725700559538991662354397936210769046278513691614289060872077238001496474180006049074893746724836083323194763260212), (1,-6308545916627973514532421692759283669829343751799254777972657893644567467945184370054188253675466455152013008913030156095684620019682333631527384307396571415401634287267370729384005602174221721011367454157314052987296406190983076879950822996176344831998502365953960279796144419134958081621457687995432394133245065837626710865527890868406954100688076639424258868622494098502361443587442588927371085420219069829879301959864410952074040370505729174633625533079886212149453312590567591173820062017483707029230744670457314515356161737948297238466495517738730662500265874410060138712342927982200750875045994741054572086141869231981216456853452713260627744229183004), (0,1809189235637266559959473450104719186414329607321150516155414440688153209278535665013031790487338003089044455590557601312270992007012890337745756713450894871041888954939865906446709867948621884602312595940724207739100989337257262169881901516309052462111272810710191926887769802816868436463347354667208786465748804268317140988933307591774890089853678922772584512417107523253646705211728201029448527425258119649605615498720896739155170147366238504562356239756028642838690091190354786409397286402279636071836626970123489191079300434807483688216536721570769407786018019133723279504506712614463699603744714910428143604728699615479980567432687450477366401497380625)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow835, specialRow3, specialRow527, specialRow5, specialRow6, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow19, specialRow21, specialRow638, specialRow27, specialRow1375, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow1239, specialRow35, specialRow531, specialRow367, specialRow891, specialRow38, specialRow42, specialRow1152, specialRow893, specialRow840, specialRow44, specialRow996, specialRow46, specialRow47, specialRow1602, specialRow997, specialRow52, specialRow641, specialRow535, specialRow54, specialRow771, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow1418, specialRow538, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow1351, specialRow643, specialRow899, specialRow386, specialRow544, specialRow1603, specialRow75, specialRow77, specialRow388, specialRow82, specialRow951, specialRow1376, specialRow90, specialRow849, specialRow91, specialRow1604, specialRow94, specialRow95, specialRow1080, specialRow96, specialRow97, specialRow552, specialRow553, specialRow98, specialRow100, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow119, specialRow648, specialRow120, specialRow400, specialRow554, specialRow557, specialRow1605, specialRow130, specialRow649, specialRow650, specialRow1199, specialRow1200, specialRow410, specialRow1379, specialRow133, specialRow1380, specialRow136, specialRow783, specialRow1000, specialRow140, specialRow142, specialRow654, specialRow145, specialRow566, specialRow1201, specialRow954, specialRow417, specialRow1606, specialRow152, specialRow1535, specialRow156, specialRow658, specialRow1384, specialRow424, specialRow571, specialRow426, specialRow659, specialRow431, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow1607, specialRow578, specialRow167, specialRow442, specialRow443, specialRow446, specialRow1608, specialRow170, specialRow665, specialRow172, specialRow173, specialRow174, specialRow580, specialRow175, specialRow179, specialRow181, specialRow453, specialRow183, specialRow1202, specialRow187, specialRow189, specialRow456, specialRow192, specialRow668, specialRow960, specialRow582, specialRow729, specialRow460, specialRow463, specialRow584, specialRow199, specialRow1005, specialRow1203, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow1611, specialRow1612, specialRow1572, specialRow1613, specialRow1574, specialRow1614, specialRow1576, specialRow1615, specialRow1578, specialRow1616, specialRow1580, specialRow1617, specialRow1618, specialRow1619, specialRow1584, specialRow1620, specialRow1586, specialRow1621, specialRow1588, specialRow1622, specialRow1623, specialRow1591, specialRow1592, specialRow298, specialRow1624, specialRow1594, specialRow1625, specialRow1596, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1628, specialRow1598, specialRow1629, specialRow1630]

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

end MartonPFR.Certificate.Klbranch31.R5
