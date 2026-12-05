import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch33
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
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special70

open Convexity

namespace MartonPFR.Certificate.Klbranch33.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,17,12,18,22,19,190,528,104,44,142,50,85,784,239,98,643,119,96,71,68,69,229,30,111,62,4,64,60,5,105,275,403,24,15,25,9,283,284,210,26,28,8,29,645,639,452,453,426,405,457,451,449,447,458,459,460,448,252,450,454,462,110,799,97,800,294,130,295,186,368,224,561,531,135,160,427,546,155,70,156,72,73,539,534,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,274,481,47,699,501,646,91,112,498,490,446,537,545,122,466,486,488,90,123,124,77,761,762,547,45,491,492,493,108,129,693,694,133,139,140,141,117,138,412,413,143,144,84,14,171,165,752,702,46,227,49,145,390,226,500,154,557,558,544,538,38,502,503,504,158,80,505,61,533,540,20,196,350,16,166,172,173,37,508,474,475,509,510,408,682,520,526,527,514,515,178,519,681,553,554,407,455,521,7,392,393,401,402,220,221,529,530,499,692,396,532,535,536,128,542,543,222,548,167,550,518,523,525,780,781,386,387,551,415,416,113,230,208,232,555,684,695,696,559,242,261,254,257,565,566,256,248,461,251,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,2,1,2,1,2,1,1,2,2,1,1,1,2,1,1,2,1,1,1,2,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-2110218110890016959339331032471636436557674150336308103699518501462990783376769093807574652467573337147899903913392276795120927241824815614615016202647790221917309597448621384347825381985937490486094403228787231434144512860361043399989167388770168171709242621132149371582763423294241704915133180919071725925910996712166803643284005319340165770891224418308712092350330614584467427131555145353736998153088293879161636434566210468592127084695350701486203066559107764758939762840006588878760509502240394469995937452494632376845972318129295574824233212320501084953834140216583256922886511805143760144969469614360613217355688471209290047686984611838113903338338), (1,-1192947922163052602904399852158434471890300921713542533686898752982144396376301112400847466441999182814443003713805734935094920727825019472714595287653929995497220069619954116493087468552719456318029601170307014989009899965256794582140394194233205270241912421756641930806325588770000668839024504622104460883749077400689052904820755814328809333374031977688303431014757556501169808972982616018898126713360474673785339708215590390784890503575118127532245469180680329845745427786296137635700634940080048012525170461420137258124050628937511452069508720487822986984640152719125010039327244795654710334681115944008587684716095244849450048606953577878257141833840), (0,329848113518625657034116650973342809898692795133893391733378283212886772793078100587578504695754305878886401248139161535773371078248935269761678799854118121701871452051292595873158556890523444767418002734031167260217466819667873367813703771952106642473907027637320662623042317008285886503883327773047087361085879611720568797811770016850958277016758736706621924532372598826986295303282826456856468169947086686203546979782469092161539199457190160477577324551855585313978557826999936477884370001230109337347136649828698983902448082162594880474594032528195952106676218132726187525808810640288233158529081119543900045833196381632757553876897516807983216969500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow351, specialRow633, specialRow3, specialRow352, specialRow527, specialRow5, specialRow528, specialRow888, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow709, specialRow24, specialRow26, specialRow27, specialRow1375, specialRow837, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow840, specialRow996, specialRow46, specialRow47, specialRow946, specialRow49, specialRow1602, specialRow997, specialRow52, specialRow641, specialRow535, specialRow54, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow772, specialRow377, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow69, specialRow383, specialRow846, specialRow72, specialRow1664, specialRow73, specialRow543, specialRow74, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow75, specialRow77, specialRow79, specialRow388, specialRow715, specialRow547, specialRow82, specialRow951, specialRow717, specialRow391, specialRow85, specialRow87, specialRow90, specialRow849, specialRow91, specialRow395, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow776, specialRow553, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow114, specialRow119, specialRow648, specialRow120, specialRow400, specialRow554, specialRow555, specialRow123, specialRow402, specialRow127, specialRow130, specialRow404, specialRow1379, specialRow901, specialRow1424, specialRow1000, specialRow142, specialRow566, specialRow1201, specialRow417, specialRow786, specialRow419, specialRow655, specialRow152, specialRow1535, specialRow154, specialRow156, specialRow658, specialRow571, specialRow426, specialRow427, specialRow959, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow578, specialRow442, specialRow446, specialRow1608, specialRow170, specialRow663, specialRow665, specialRow172, specialRow173, specialRow906, specialRow666, specialRow725, specialRow580, specialRow175, specialRow179, specialRow181, specialRow907, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow583, specialRow195, specialRow460, specialRow463, specialRow584, specialRow196, specialRow199, specialRow1203, specialRow730, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow593, specialRow1665, specialRow1666, specialRow1667, specialRow1668, specialRow1669, specialRow1670, specialRow1671, specialRow1672, specialRow1673, specialRow1674, specialRow1675, specialRow1676, specialRow1677, specialRow1678, specialRow1679, specialRow1680, specialRow1681, specialRow1682, specialRow1683, specialRow1684, specialRow1685, specialRow1686, specialRow1687, specialRow298, specialRow1688, specialRow1689, specialRow1690, specialRow1691, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1692, specialRow1661, specialRow1693, specialRow1694]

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

end MartonPFR.Certificate.Klbranch33.R5
