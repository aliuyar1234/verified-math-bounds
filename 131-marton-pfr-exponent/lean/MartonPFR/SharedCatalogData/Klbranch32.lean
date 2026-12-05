import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch32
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
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special68
import MartonPFR.ResolvedData.Special69

open Convexity

namespace MartonPFR.Certificate.Klbranch32.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,102,104,44,528,527,526,84,14,165,66,17,12,18,142,50,85,784,239,98,643,119,96,436,70,71,68,69,5,105,275,403,60,24,15,25,19,9,283,284,210,26,28,8,29,30,645,22,639,446,447,448,449,450,451,452,453,426,459,558,458,460,405,457,252,454,462,62,110,294,130,295,20,186,128,368,224,561,531,135,427,546,155,156,72,73,539,534,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,103,99,100,274,481,47,699,501,646,111,91,112,4,498,490,16,113,537,545,122,90,123,124,77,761,762,547,45,491,492,493,455,692,108,129,693,466,694,132,158,487,139,140,141,117,138,412,413,143,144,499,702,46,227,49,145,390,226,500,154,557,544,538,38,502,503,486,504,80,505,61,533,540,196,350,166,171,172,173,37,508,474,475,509,510,795,796,797,520,703,704,514,515,181,178,553,554,407,521,392,393,740,741,401,402,220,221,529,530,396,532,535,536,488,542,543,222,548,167,550,408,7,780,781,230,720,415,416,551,208,232,229,518,681,246,650,555,684,695,696,559,242,261,254,257,565,566,256,248,461,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-4160840535766723476737905175020759197312540631037201510192968849117705901079096640465911408318966338601598435197458268818517609742696051125402641736323597087719656523344107138328680690311375867265648266170126055693322240124949642518878948968089461379041242359838526667414934311935289771273316730299811004554998749505018514288822867847914795910403476517731094843231405724255193125397136051358326361807772774802227303525237945982519632476215881789722471093942185905618965681271686105238012969723792873607237139646962324125254553020416340494111707205345640098472685275175076368834237067677392723903571946171905890032978494211887853504664787242), (1,-2304758378102245867268801559837470427891123909218281556873657091106188593640970390405951063609907803475062696949284890471052720901627065434217588703633302420286307412781545026761065911861394650745303047664637899572867907198401574408288608984158456635091868387865365657989789380917844612301446730509748834600065377863764361199105343553162774664560635087194170478472736474966325835798555021526773102680017223043153712233048365633816851889142267582070760120435551184536953180579467815211268351159239161395587887355612248046751235748825646734719455506054732380247063044748385182178953448334093675789001347748532168270456021604437271896362885795), (0,646019632110313538224981637725259327798261559429895692948908096010015192854852940654328786092893096378239107383325364305127557628019487140613759064860055123787638824838347836622811419049344408336118062322190715497086221653071219270358707692579870594683841335673710146046520298123436960335752682769341298187917612734499954354617912599163206502783977694036286845170661760157576935480549412637027595249655890030009413362673442791446668839058708873213303779172586267996197832494861897611310133069878067667643916001906823470671717363780774304500359589642132789973589783606490711041543705257112449701549185177588349299234789054844687360804430625)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow350, specialRow835, specialRow765, specialRow351, specialRow3, specialRow352, specialRow527, specialRow1147, specialRow5, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow13, specialRow358, specialRow14, specialRow942, specialRow1631, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow22, specialRow24, specialRow638, specialRow27, specialRow1375, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow38, specialRow42, specialRow1151, specialRow1152, specialRow840, specialRow44, specialRow996, specialRow46, specialRow47, specialRow49, specialRow1602, specialRow997, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow53, specialRow1632, specialRow771, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow538, specialRow377, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow543, specialRow74, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow545, specialRow77, specialRow388, specialRow848, specialRow547, specialRow82, specialRow951, specialRow1633, specialRow548, specialRow391, specialRow87, specialRow89, specialRow90, specialRow91, specialRow92, specialRow394, specialRow395, specialRow94, specialRow95, specialRow96, specialRow97, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow119, specialRow648, specialRow120, specialRow554, specialRow1081, specialRow722, specialRow127, specialRow559, specialRow850, specialRow650, specialRow1379, specialRow133, specialRow653, specialRow142, specialRow143, specialRow417, specialRow568, specialRow150, specialRow152, specialRow1535, specialRow657, specialRow154, specialRow156, specialRow424, specialRow426, specialRow1318, specialRow432, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow575, specialRow578, specialRow167, specialRow442, specialRow446, specialRow1608, specialRow665, specialRow172, specialRow173, specialRow906, specialRow666, specialRow580, specialRow175, specialRow179, specialRow181, specialRow183, specialRow667, specialRow188, specialRow907, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow729, specialRow460, specialRow463, specialRow584, specialRow196, specialRow199, specialRow1005, specialRow855, specialRow730, specialRow467, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow1611, specialRow1634, specialRow1635, specialRow1636, specialRow1637, specialRow1638, specialRow1639, specialRow1640, specialRow1641, specialRow1642, specialRow1643, specialRow1644, specialRow1645, specialRow1646, specialRow1647, specialRow1648, specialRow1649, specialRow1650, specialRow1651, specialRow1652, specialRow1653, specialRow1654, specialRow1655, specialRow298, specialRow1656, specialRow1657, specialRow1658, specialRow1659, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1660, specialRow1661, specialRow1662, specialRow1663]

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

end MartonPFR.Certificate.Klbranch32.R5
