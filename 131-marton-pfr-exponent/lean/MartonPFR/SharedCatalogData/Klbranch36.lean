import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch36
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
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74

open Convexity

namespace MartonPFR.Certificate.Klbranch36.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,105,275,379,3,26,436,96,70,71,68,69,229,30,111,9,27,785,19,60,5,403,24,15,25,283,284,210,29,645,22,639,119,98,446,447,448,449,450,451,452,453,426,405,457,458,459,239,454,460,252,462,62,110,274,61,536,533,427,537,540,186,368,224,155,156,72,73,35,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,99,100,481,534,542,47,699,501,646,91,112,14,84,16,113,122,90,45,466,486,487,488,123,124,489,406,77,761,762,490,396,491,492,493,108,129,693,694,131,132,64,133,130,139,140,141,117,138,547,548,412,413,143,144,158,4,498,46,227,49,145,390,226,500,20,135,128,154,557,558,561,544,538,38,502,503,504,80,505,541,196,350,535,165,166,171,172,173,174,175,176,177,37,508,474,475,509,510,408,461,464,514,515,213,181,519,518,520,553,554,407,389,391,455,521,8,7,392,393,220,221,28,526,527,529,530,295,499,692,531,532,539,543,222,545,546,167,550,681,780,781,551,552,230,401,402,516,517,242,495,178,415,416,232,246,650,555,684,695,696,559,261,257,565,104,566,256,248,560,251,160,208,798,571,570,578,579,445,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,254,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], [(2,-153643250025460296572210556594832380745651947335407326679996650083345750127350562668084878121514298759824785171205733677278013128010178964175480666949255754916569862612272624129497554582244367365924991837143055550599461384997914037868263176323890642777580625075147567386303586693742423112904196963342631433417396263117959342344592508468000598011681367974901106676544641856056285779726817871540943195952742365581168771878745493027899870542436356438650117431042178934464555697562425098554450472930205222219774743351659685290335883795500146613882394886078480892932726533127516980640711030096891796475617545142149640137690986671165145100397597658183532989803325568), (1,-95557541586701585667585372550367437885524765718229982287710381654515488403218264664935410710174945889518889957414824312766848967388724352539755387520123474532701017377767954794443061123338686776210408294070435188607294434813938698032986917447408477061296289194503712245325979470039958825054658732091165559308186440827908832858043423381258799868922366178766643710864940259179641671362768226749414677812510303900691196615449804466379101407663104517841764040313607038029778738321814722798331022375766396393064549278320217146074656437799890362430752722381629687551789577689963551430291886631022192815808820538225470730777761664761975083531598763469122042085220103), (0,24631327589740526309479983257942972572723241819891563422458516668124380541140147496226105767667881711089957357579877192520743977871909258203553065195605932899748084233952901965530081715383692599649299762318251276447968294919556770226544911336940902365722064520865205057048868178422961452297553881564820016333151723435680280605045354977001020437792196164546471052695028103308933688503721896757936742441916884907884372950978964732642864403084207418682965380137486110811299468430907209697797585777686348531825260070447517130890514748227228729556924821699007372989379765028845899557234667615377404764202950067059581860456431930907785533212746899370128170325678125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow708, specialRow1147, specialRow5, specialRow528, specialRow354, specialRow6, specialRow766, specialRow7, specialRow355, specialRow357, specialRow1754, specialRow13, specialRow358, specialRow14, specialRow16, specialRow17, specialRow18, specialRow1459, specialRow19, specialRow21, specialRow22, specialRow1755, specialRow1756, specialRow1489, specialRow26, specialRow27, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow1150, specialRow38, specialRow892, specialRow42, specialRow1151, specialRow1152, specialRow44, specialRow46, specialRow47, specialRow48, specialRow49, specialRow50, specialRow1602, specialRow370, specialRow51, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow1153, specialRow61, specialRow642, specialRow63, specialRow65, specialRow1717, specialRow67, specialRow379, specialRow380, specialRow68, specialRow69, specialRow847, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow1757, specialRow1603, specialRow75, specialRow387, specialRow77, specialRow82, specialRow951, specialRow716, specialRow773, specialRow718, specialRow774, specialRow87, specialRow392, specialRow90, specialRow849, specialRow91, specialRow395, specialRow95, specialRow775, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow99, specialRow100, specialRow105, specialRow107, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow648, specialRow120, specialRow400, specialRow720, specialRow554, specialRow555, specialRow402, specialRow557, specialRow127, specialRow404, specialRow131, specialRow650, specialRow406, specialRow407, specialRow723, specialRow1199, specialRow1200, specialRow1379, specialRow852, specialRow414, specialRow140, specialRow141, specialRow142, specialRow902, specialRow145, specialRow1201, specialRow417, specialRow1698, specialRow152, specialRow156, specialRow157, specialRow571, specialRow959, specialRow724, specialRow431, specialRow432, specialRow574, specialRow162, specialRow163, specialRow164, specialRow1758, specialRow437, specialRow575, specialRow440, specialRow578, specialRow167, specialRow442, specialRow446, specialRow1608, specialRow665, specialRow172, specialRow173, specialRow666, specialRow579, specialRow580, specialRow175, specialRow452, specialRow181, specialRow453, specialRow187, specialRow188, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow582, specialRow583, specialRow195, specialRow460, specialRow463, specialRow1759, specialRow584, specialRow196, specialRow199, specialRow1005, specialRow586, specialRow1203, specialRow467, specialRow218, specialRow587, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1760, specialRow1761, specialRow1762, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow1763, specialRow593, specialRow1764, specialRow1765, specialRow1766, specialRow1767, specialRow1768, specialRow1769, specialRow1770, specialRow1771, specialRow1772, specialRow1773, specialRow1774, specialRow1775, specialRow1776, specialRow1777, specialRow1778, specialRow1779, specialRow1780, specialRow1781, specialRow1782, specialRow1783, specialRow1784, specialRow1785, specialRow1786, specialRow1787, specialRow298, specialRow1788, specialRow1789, specialRow1790, specialRow1791, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1792, specialRow1793, specialRow1753]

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

end MartonPFR.Certificate.Klbranch36.R5
