import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch46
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common55
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common57
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common80
import MartonPFR.ResolvedData.Common81

open Convexity

namespace MartonPFR.Certificate.Branch46.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,26,275,520,519,427,7,8,102,104,44,528,527,526,142,50,85,643,119,96,19,5,135,229,30,111,105,403,60,9,283,284,210,28,29,18,645,22,639,98,446,447,448,452,453,426,405,457,451,449,458,459,239,454,460,252,450,462,537,536,461,463,464,465,294,130,295,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,12,73,539,541,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,66,103,100,274,481,47,699,501,646,14,15,84,16,113,57,55,114,59,116,545,69,122,81,80,93,126,127,547,45,491,492,493,455,692,129,693,466,694,131,62,132,64,133,90,487,546,110,139,140,141,25,117,138,412,413,143,144,406,158,4,498,499,227,49,145,390,226,500,490,154,91,157,38,502,503,486,504,124,655,656,657,658,659,505,223,196,350,675,683,171,172,166,173,174,175,176,177,37,508,474,475,509,510,408,61,728,192,514,515,705,706,707,516,517,6,181,662,663,664,518,553,554,389,391,521,392,393,82,401,402,220,221,523,525,529,530,396,531,532,533,534,535,488,538,540,542,543,222,544,548,167,550,681,551,230,71,24,17,153,232,556,555,415,416,684,558,557,441,11,695,696,685,240,697,698,242,261,559,245,562,257,136,565,686,566,149,248,561,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-2040000352302190388149606508967133028956411514823441201495143409380951951104379566857306260968961318805777477582918931932330371702535631552092890090258786342747047050759521189212580545784843834428969663111399119625895853783884174368042642387927001128339455198132680688822613269433313987699050964901293502372644514991012994097446574836803372245494255952766802429925893303325922851875432869871210694573450514712043445927460088644220235748980601442528725597505048915443777428128531884080534466659358842463348637525799261202876430298799966770302281147225654259426380276213170415542049013384261463357118082783766711658315717154428100348357362273951344588773982415998365812878881215045054625967002787024295170945962320740309266354741752578302542608625659264464947975366), (1,-536433132742696634970096490575164840096032496885884393615345022356674269044718013273792278849012146469024032799507393293885246751333605406247520616475221210886156318216272909830892078241271173371457541169084340049969516363026369295548061360620027665923796074381653615846178729120268538846859744373799489210056925925723098224090169397899356009145728795685022285502540131330327792100940344230993994876873111850537163366766627531324121236732427454016484462821024250842644889431870246810756033090079561940777729214319296315138245735525285012090738369917478492121588162664401051953159277537893028784563731232652808223987848779950123157968168860822889961816663409203023969131507086053683263159356759993630525254635522641503593880759469336396822447373150289684994253387), (0,234413111561853118715289524824346570623278320298061332500758072183885411597322177272119427000512438401102960317665185550942148429004965566069059678840199222401299066441749253076920652091932402154158248553205877155244119749390210252744974564258084541983006558791208652223011361253891274503583926345870527987739955936115680532159836696183610703669057448666715124829266455660829774465281023540637341138962062183024606956132347357202874599773196968199336099659225477911322772766309936398242907724488611689144390500908702709930818402687942148765729427826701987729759465100323846390500519723465921441157715316555513172941009911638827870636090573528154452253447987193222038601622603290888174329345567279196685488874396015905412361841028587368774805977209616257976462500)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow1926, commonRow760, commonRow761, commonRow3, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow9, commonRow376, commonRow10, commonRow377, commonRow378, commonRow14, commonRow379, commonRow698, commonRow15, commonRow540, commonRow381, commonRow1781, commonRow19, commonRow20, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow44, commonRow634, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow767, commonRow47, commonRow49, commonRow53, commonRow54, commonRow547, commonRow548, commonRow57, commonRow58, commonRow769, commonRow60, commonRow1010, commonRow62, commonRow549, commonRow404, commonRow63, commonRow64, commonRow65, commonRow66, commonRow770, commonRow70, commonRow550, commonRow71, commonRow73, commonRow772, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow78, commonRow833, commonRow80, commonRow81, commonRow82, commonRow640, commonRow773, commonRow418, commonRow554, commonRow83, commonRow85, commonRow422, commonRow86, commonRow877, commonRow556, commonRow423, commonRow89, commonRow424, commonRow641, commonRow91, commonRow93, commonRow427, commonRow96, commonRow97, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow103, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow430, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow778, commonRow1295, commonRow121, commonRow643, commonRow123, commonRow128, commonRow1296, commonRow443, commonRow446, commonRow135, commonRow565, commonRow708, commonRow647, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow158, commonRow715, commonRow1139, commonRow1059, commonRow164, commonRow786, commonRow717, commonRow456, commonRow167, commonRow168, commonRow169, commonRow172, commonRow173, commonRow175, commonRow176, commonRow719, commonRow573, commonRow720, commonRow574, commonRow458, commonRow657, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow192, commonRow196, commonRow462, commonRow197, commonRow198, commonRow199, commonRow463, commonRow578, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow579, commonRow659, commonRow790, commonRow660, commonRow580, commonRow582, commonRow208, commonRow209, commonRow211, commonRow584, commonRow213, commonRow723, commonRow724, commonRow480, commonRow725, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow933, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow1927, commonRow1928, commonRow1929, commonRow1363, commonRow1335, commonRow1930, commonRow1931, commonRow1932, commonRow1338, commonRow1933, commonRow1934, commonRow1935, commonRow1936, commonRow1937, commonRow1938, commonRow1939, commonRow1376, commonRow1344, commonRow1940, commonRow1941, commonRow1942, commonRow1943, commonRow1944, commonRow1349, commonRow510, commonRow1945, commonRow1384, commonRow1946, commonRow1947, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow869, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1355, commonRow1948, commonRow1949, commonRow1356]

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

end MartonPFR.Certificate.Branch46.R5
