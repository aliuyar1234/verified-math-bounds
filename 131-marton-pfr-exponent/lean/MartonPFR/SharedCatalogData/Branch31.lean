import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch31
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common66

open Convexity

namespace MartonPFR.Certificate.Branch31.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,427,7,8,102,104,44,528,527,526,17,12,18,142,50,85,643,119,96,171,84,172,229,30,111,5,105,275,403,60,19,9,283,284,210,26,27,28,29,22,440,700,645,639,98,446,447,448,449,450,451,452,453,426,405,457,458,459,460,252,462,62,110,701,518,3,455,160,692,20,186,128,368,477,66,759,224,155,68,70,156,72,73,539,541,35,471,120,86,473,88,39,294,380,381,382,476,478,479,480,101,103,100,461,145,135,746,274,481,47,699,501,646,91,112,14,15,16,113,537,545,69,122,466,486,488,130,90,45,487,37,647,648,490,547,491,492,493,108,129,693,694,132,158,139,140,141,25,117,138,412,413,143,144,222,4,498,46,227,49,390,226,500,154,157,503,504,124,80,505,61,546,540,196,350,166,760,743,173,508,474,475,509,510,178,179,386,387,514,515,729,730,516,517,521,392,393,401,402,220,221,529,530,295,499,396,531,532,533,534,535,536,538,542,543,544,548,167,550,571,408,123,551,230,553,554,555,71,181,24,232,708,709,520,415,416,684,695,38,696,557,242,261,559,558,561,254,257,241,563,565,566,256,248,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], [(2,-9678545264819586697453219306460823790821438762000863622777684491613639612143536159636542979476136982406635053930340003862269602750127499412981192601619161990288107436875109615368759671706427693884276437896202804498916158110679120705718093365493101496094296774967330858465922906225983513197028042169659637829285514763915381918974027358472310646798193426742500809190768379099828638823433176044007776228826501323310485566187864880215720269204680674522398136805841243342234917946535778429246353116190144523587176680364899463814342212980742512146278588040822317682864824723841219054551840840182704165540888662381191364319092475899659492871709366461026693727864), (1,-5170048338696159088230614822313317080431350756324216569228757823854376796044447162396745537635751716945340114241893388363269377724054254965374703937919342331501858431465728520771776316555747696085213214559566712144682836867251992267428648366388738295595527735305366641270018996102934676451284902530271713494404482919276663377136549093176010387355869841759508100282175918806149933759435475294925832358220197749884480629289331564276827011673734446198924369643943493650902253195808017706641377619512295827998181558418984876525590813081660890289087842192509461877443314021420115444476235488824905083346162097929018143583359735333900658877958158268730419262562), (0,1475462977359091394709131460225810688967730446264733377278795077373252446601098262683822950477157947049709768959441011745954792997565117763028122886226092626995439607087922665785310723639572470060967660908630940934449461568018716414192807643654794693443737001572912610111823919768788631767257677212707563058689226359921270823788821765420484660986898773261588718834624306751413549695934601710757048350940060405477134273809910479185602927213757247789869251738010893063437257849230365560076533355207578405905269677040194523489216411469268524831772757008701266980275019491238695165472169984859610023258329473760637822740441996859435287991321047886119715653125)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1, commonRow761, commonRow365, commonRow3, commonRow4, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow629, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow378, commonRow14, commonRow379, commonRow15, commonRow381, commonRow18, commonRow631, commonRow633, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow1569, commonRow33, commonRow35, commonRow1526, commonRow37, commonRow765, commonRow38, commonRow39, commonRow40, commonRow395, commonRow41, commonRow1570, commonRow398, commonRow634, commonRow45, commonRow635, commonRow545, commonRow546, commonRow920, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1129, commonRow57, commonRow769, commonRow60, commonRow62, commonRow549, commonRow63, commonRow64, commonRow922, commonRow66, commonRow67, commonRow70, commonRow71, commonRow1571, commonRow73, commonRow408, commonRow74, commonRow409, commonRow1572, commonRow413, commonRow77, commonRow414, commonRow416, commonRow80, commonRow834, commonRow418, commonRow83, commonRow556, commonRow423, commonRow89, commonRow424, commonRow91, commonRow93, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow103, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow433, commonRow111, commonRow113, commonRow434, commonRow558, commonRow117, commonRow560, commonRow1527, commonRow121, commonRow1219, commonRow439, commonRow881, commonRow440, commonRow128, commonRow129, commonRow1573, commonRow1296, commonRow443, commonRow444, commonRow645, commonRow131, commonRow446, commonRow708, commonRow647, commonRow838, commonRow451, commonRow150, commonRow712, commonRow155, commonRow158, commonRow651, commonRow653, commonRow1574, commonRow456, commonRow168, commonRow169, commonRow171, commonRow172, commonRow1575, commonRow573, commonRow183, commonRow184, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow1060, commonRow192, commonRow194, commonRow195, commonRow462, commonRow197, commonRow577, commonRow463, commonRow721, commonRow200, commonRow840, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow660, commonRow580, commonRow1576, commonRow468, commonRow207, commonRow209, commonRow791, commonRow1577, commonRow216, commonRow480, commonRow725, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow662, commonRow272, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1578, commonRow1579, commonRow1534, commonRow1580, commonRow1536, commonRow1581, commonRow1538, commonRow1582, commonRow1540, commonRow1583, commonRow1542, commonRow1584, commonRow1585, commonRow1586, commonRow1546, commonRow1587, commonRow1548, commonRow1588, commonRow1550, commonRow1589, commonRow1590, commonRow1553, commonRow1554, commonRow1591, commonRow1556, commonRow1592, commonRow1558, commonRow317, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow1593, commonRow328, commonRow329, commonRow520, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1594, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow1595, commonRow534, commonRow1596, commonRow1597, commonRow1562, commonRow1598, commonRow1565]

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

end MartonPFR.Certificate.Branch31.R5
