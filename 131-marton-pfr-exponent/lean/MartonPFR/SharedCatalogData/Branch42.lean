import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch42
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common76
import MartonPFR.ResolvedData.Common77

open Convexity

namespace MartonPFR.Certificate.Branch42.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,142,50,85,96,229,30,111,5,105,275,403,60,19,9,283,284,210,26,27,28,29,18,526,44,700,645,22,639,446,447,448,449,450,451,454,405,457,460,252,426,453,458,452,62,110,462,701,518,461,463,464,465,294,130,295,3,455,160,692,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,12,73,539,534,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,102,66,103,100,274,481,47,699,501,646,4,535,14,15,84,16,113,57,55,114,59,116,537,545,69,122,466,486,488,490,81,80,93,126,127,45,491,492,493,129,693,694,131,132,64,133,158,497,139,140,141,25,117,138,412,413,143,144,498,227,49,145,390,226,500,154,91,157,38,502,503,504,505,547,541,499,223,196,350,675,683,171,172,166,239,167,173,174,175,176,177,37,508,474,475,90,509,510,408,731,732,208,514,515,705,706,707,716,717,407,516,517,6,181,662,663,664,553,554,389,391,521,392,393,733,734,401,402,220,221,529,530,396,531,532,533,538,540,542,543,222,487,544,548,550,655,571,551,230,459,557,558,536,71,82,24,17,153,232,427,519,61,546,520,708,104,709,556,555,415,416,684,441,695,696,242,261,559,561,254,562,257,685,563,565,686,566,256,248,251,570,578,598,609,579,593,594,597,585,584,588,587,595,596,574,575,599,600,591,592,601,602,603,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-53179403520058098717233632139468488792027924469182629334350711718670443143135956467801767927114864324696598456995669325154580484369611822051057048547478348616735501304292954338020326114497367230089431940910814910903253466513542933036929550446677228409633131096586407475457761890241932279258287582883692803504024044631885263517720520648283503139121698619038516781369520071111896142683402060890994055085012072700449260415845819101555130377353849900439529898325402578336982764449616121023680594935651088963533459700970386063639625839786868451943040851699987358718691109965399421619762140491560772949986159500112461228663000935213711799142242216620178958596607329027102974349787148459213359504219068905317609752628990906), (1,-51087371722821676472165924788296227539553327326961250284438274302121571750946590499370157878717318731410050972067717971973656306993410459966118188759928862571045066002772492974278034960096669153546158355848165133821887046096463008780336488097347097214280662643807755461825939809576263005921604037584108264117072650177677435538528483462105149032699092538282289871126663316808696048974347365955977098034679672205279865189599716075343041144733834397164526305095286183723540755294190819419104086235452154972746332348767127360806877374962270444977865890039250615493829504735459269301728199067795195664031959224577532101170779903862999360667138185199888544517443911153467809570064965321315920742054303676920795684398625252), (0,9098947752841728987813040372102120393539672582747708843733888096260666753850177121516806277600300183603055694195478044640981136938052313914827569950885470207538175931914658512969903373831966200411053961465628440703619056478188857364058544461249018942663828917478873504046264965563528776099248258415139345727370073728260245071756011030711889927284731683152232097400453080298803550082972649104615928302735528768156672730740704415336076398261224485516306873439946997404810769379643420326750885422017642708163807996987785243017766656015387520808830727200077448906910163222918956804577047296174880768325266524063375691545052505051652548282239840271325043860631565505817918516606418253663484388523072236081944528575460000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow3, commonRow4, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow629, commonRow9, commonRow10, commonRow11, commonRow12, commonRow378, commonRow14, commonRow15, commonRow540, commonRow762, commonRow1784, commonRow631, commonRow19, commonRow20, commonRow633, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1008, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow35, commonRow830, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow40, commonRow398, commonRow44, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow637, commonRow47, commonRow49, commonRow53, commonRow54, commonRow57, commonRow769, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow69, commonRow770, commonRow70, commonRow550, commonRow71, commonRow1133, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow876, commonRow80, commonRow640, commonRow773, commonRow704, commonRow418, commonRow554, commonRow555, commonRow83, commonRow85, commonRow86, commonRow877, commonRow878, commonRow556, commonRow423, commonRow89, commonRow879, commonRow424, commonRow91, commonRow93, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow106, commonRow429, commonRow107, commonRow108, commonRow430, commonRow432, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow115, commonRow434, commonRow117, commonRow119, commonRow777, commonRow560, commonRow1527, commonRow121, commonRow643, commonRow880, commonRow437, commonRow128, commonRow705, commonRow882, commonRow1296, commonRow443, commonRow446, commonRow135, commonRow565, commonRow708, commonRow1298, commonRow1861, commonRow1862, commonRow649, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow713, commonRow714, commonRow156, commonRow157, commonRow160, commonRow784, commonRow651, commonRow1059, commonRow653, commonRow786, commonRow717, commonRow167, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow176, commonRow573, commonRow183, commonRow575, commonRow1493, commonRow657, commonRow186, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow199, commonRow200, commonRow787, commonRow465, commonRow788, commonRow789, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow660, commonRow580, commonRow582, commonRow209, commonRow791, commonRow211, commonRow725, commonRow1749, commonRow1832, commonRow222, commonRow223, commonRow225, commonRow1787, commonRow726, commonRow1833, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow288, commonRow587, commonRow1834, commonRow1835, commonRow1836, commonRow1837, commonRow1838, commonRow1839, commonRow1840, commonRow1841, commonRow1842, commonRow1843, commonRow1844, commonRow1845, commonRow1846, commonRow1847, commonRow1848, commonRow1849, commonRow1850, commonRow1851, commonRow1852, commonRow1853, commonRow1854, commonRow1855, commonRow1856, commonRow510, commonRow1857, commonRow1858, commonRow1859, commonRow1860, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1828, commonRow325, commonRow326, commonRow1171, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534]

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

end MartonPFR.Certificate.Branch42.R5
