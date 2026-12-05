import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch35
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
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special72
import MartonPFR.ResolvedData.Special73

open Convexity

namespace MartonPFR.Certificate.Klbranch35.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,22,19,190,528,104,44,142,50,85,784,239,98,643,119,96,71,68,69,229,30,111,5,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,29,526,821,440,645,639,446,447,448,449,450,451,405,457,458,459,453,460,252,452,454,462,62,110,224,155,70,3,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,822,555,101,102,66,103,274,481,47,699,501,646,91,112,537,545,122,90,123,124,490,135,186,77,761,762,45,491,492,493,108,129,693,466,694,487,130,139,140,141,117,138,412,413,4,498,84,14,171,165,752,702,46,227,49,145,390,226,500,20,128,154,557,558,561,544,538,38,502,503,486,504,158,80,505,144,143,426,547,541,415,392,816,368,196,350,166,172,173,37,508,474,475,509,510,514,515,518,520,778,779,553,554,407,389,391,455,521,393,401,402,220,221,529,530,295,499,692,396,531,532,533,535,536,488,539,540,542,543,222,546,548,167,550,523,525,408,780,781,551,7,823,61,534,681,242,495,178,416,113,230,208,232,824,825,684,695,696,559,261,254,257,427,565,566,248,461,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1], [(2,-6465499110580093893655741611913386932073642723357608508789094362015842924123500230420141440153349470990380945157508732017536346473739282327757382257370809669789839136668273494093621317286305349665383053771580710906467829059242775941011652192683424300117070963603060324799456904972389977573123773741043209494067203323437777403075371540129735173868726624524060853528773887539396730160436992474171685114749136947891985512649542137264569656754419492295874835841241125087804931803590403439725756848880763201361667089771418453938214980109047735612662372029817367530915753979651601186484063266208861474852811328065996943410767776518317290286499017811246819208864622), (1,-3925908146624791534782642627567791593587843438429396360840797291492658377573277610714854916925864047325329066588442800663435466483444976155960242184963212295508374995214659083302082391251578025687936642857121382139291045573953551393382180262946041132030247341594217515015385567261686043805585030691184737015875914359154868166840829141381664013788826156722800135907897299305737152907554224685490538252473589818475638781624834336167324133468403445995635647315906171953790793676603038539053510446572870913923357573388162438965550498937144070925579354682525690277033329346961083462689674441548881824586074080469004906006471038922093984366705809054304612409952109), (0,1030850169648374371871461406062782197858220265986560001283794793923952838365920022995861722602594389962535311243416090104534706585373563960908449807314791100359696665755432756647983728683896643206057825140602403108427392762086368661429276341911529769733394955936834760465818026599480779608815919538453951242336680103504092415959797736339063106690383805577646537032432290221244068886728824597122209275816377919401769891690050468875611392811751681138738983049004464441809545129648828848948518983296766546304411066673106748815153017802242301683179688745575550920537126023062103762561250940753281634104973306568341560701002366394394532657990322733142533008599375)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow633, specialRow3, specialRow352, specialRow527, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow1715, specialRow1148, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow27, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow1716, specialRow367, specialRow38, specialRow42, specialRow1152, specialRow996, specialRow46, specialRow47, specialRow49, specialRow534, specialRow1602, specialRow51, specialRow52, specialRow641, specialRow535, specialRow771, specialRow56, specialRow373, specialRow59, specialRow61, specialRow772, specialRow377, specialRow642, specialRow63, specialRow1717, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow1242, specialRow69, specialRow897, specialRow1718, specialRow72, specialRow73, specialRow543, specialRow74, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow77, specialRow82, specialRow951, specialRow548, specialRow774, specialRow86, specialRow87, specialRow392, specialRow89, specialRow90, specialRow91, specialRow394, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow98, specialRow99, specialRow100, specialRow101, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow108, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow554, specialRow123, specialRow558, specialRow127, specialRow404, specialRow405, specialRow406, specialRow1719, specialRow1720, specialRow651, specialRow409, specialRow132, specialRow1379, specialRow414, specialRow1697, specialRow142, specialRow902, specialRow145, specialRow417, specialRow786, specialRow419, specialRow1698, specialRow569, specialRow655, specialRow152, specialRow154, specialRow156, specialRow427, specialRow959, specialRow431, specialRow1721, specialRow1722, specialRow162, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow1607, specialRow575, specialRow440, specialRow578, specialRow442, specialRow1608, specialRow170, specialRow663, specialRow665, specialRow172, specialRow173, specialRow906, specialRow666, specialRow580, specialRow175, specialRow179, specialRow181, specialRow453, specialRow183, specialRow1202, specialRow667, specialRow189, specialRow456, specialRow192, specialRow668, specialRow796, specialRow582, specialRow459, specialRow460, specialRow463, specialRow584, specialRow196, specialRow199, specialRow1005, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow1723, specialRow1724, specialRow1725, specialRow1726, specialRow1727, specialRow1728, specialRow1729, specialRow1730, specialRow1731, specialRow1732, specialRow1733, specialRow1734, specialRow1735, specialRow1736, specialRow1737, specialRow1738, specialRow1739, specialRow1740, specialRow1741, specialRow1742, specialRow1743, specialRow1744, specialRow1745, specialRow1746, specialRow298, specialRow1747, specialRow1748, specialRow1749, specialRow1750, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1751, specialRow1752, specialRow1753]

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

end MartonPFR.Certificate.Klbranch35.R5
