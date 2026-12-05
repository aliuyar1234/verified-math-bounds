import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch41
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
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common72
import MartonPFR.ResolvedData.Common74
import MartonPFR.ResolvedData.Common76
import MartonPFR.ResolvedData.Common77

open Convexity

namespace MartonPFR.Certificate.Branch41.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,119,96,643,7,8,26,520,98,102,104,44,528,527,526,142,50,85,229,30,111,5,105,275,403,60,19,9,283,284,210,28,29,18,639,22,645,744,745,405,446,447,448,452,453,426,454,457,451,449,458,459,460,252,450,62,110,462,537,536,461,463,464,465,20,186,128,368,224,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,66,103,100,274,481,699,38,646,502,47,501,4,498,490,14,15,84,16,113,57,55,114,59,116,545,69,122,90,45,466,486,487,488,649,75,160,81,80,93,126,127,491,492,493,455,692,129,693,694,131,132,64,133,158,130,427,546,535,139,140,141,25,117,138,412,413,143,144,227,49,145,390,226,500,747,748,154,91,157,503,504,124,505,196,350,750,675,683,171,172,166,167,173,37,508,474,475,509,510,386,387,514,515,705,706,707,516,517,6,181,553,554,521,392,393,522,523,524,525,175,770,401,402,220,221,529,530,295,499,396,531,532,533,538,540,541,542,543,222,544,547,548,550,655,571,518,551,408,123,230,539,71,682,556,82,24,17,153,232,147,681,534,246,650,555,415,416,239,684,557,558,441,695,696,61,685,240,697,698,242,261,559,561,254,562,257,136,563,565,686,566,256,248,251,570,578,598,609,579,593,594,597,585,584,588,587,595,596,574,575,599,600,591,592,601,602,603,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,245,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,1,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-159567581221349975157150817520540866719337637692470387466240801718212297379330832762686538775369745750092200385127850798668024671381542241362630635388676052700042924000878080367827668999818073756894435046363448766531157939640949484877079903330948926704411504874206259684882560488173100667765080533869918641252141021717381836623274693543873602617157777730538656475934730118448162571481104943818960587605524953558835872232420952083718706651154203033454023319703062530561743726686329608661273306992718435505381921195118703745109113125792473880339110919948830225939611743393072245234201018183692675588557245749319346366258067154558613628472357138858843711278838190176635655615095391113090323079710379746220241015636194730), (1,-152873663607878516473600165438783773432000369863102998194729401115768084309202511678471760625025609395633288830479794978169895984884608593647594344552318401393412062067502551263490448067859795118485512900729608407680987910438400476954307970720718556105655315107756177885621416150761706485617238412520619101215604249240296840422481383670983068542103173766627331172842607125467333932085569728101742698871878055374656488871887424991170635374529059353557374534720923053509497905449769850455653529872133310125528843222690247526954792984429635710117943004537600694465191894806736902035844796305684484067375564736685838958801322286454581068980626926478007105816096058507248474116366102505590484871391809363721925413298869759), (0,27296846404975966671628550888027213602974067246940690961604452408538551628587385765282698913429617011264989401326907121087363042405251753438818379753935620807390230734356938364230696995209462199467442461523520829589540646949664436177112462117301331133127171981478622223337846647588766102578351393715256556048287187933533900534590354420228080531129164391184119380519176499117416041399699494702653412493232141089611666881790536601453547925076467948268914454178941960905847011461471861805969609277327877769058960918848667200503403583183640052442775462620200679727020862546789757907271088924513542437370718460276765264005507584179885996102210283218822908109542677248635240689471257492256799921589118320018610472140315000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow1125, commonRow760, commonRow2, commonRow761, commonRow3, commonRow4, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1127, commonRow1128, commonRow9, commonRow10, commonRow377, commonRow12, commonRow378, commonRow14, commonRow379, commonRow15, commonRow540, commonRow1784, commonRow18, commonRow1781, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow34, commonRow35, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow395, commonRow42, commonRow43, commonRow44, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow1785, commonRow47, commonRow49, commonRow53, commonRow54, commonRow769, commonRow60, commonRow1130, commonRow62, commonRow549, commonRow63, commonRow64, commonRow66, commonRow70, commonRow1011, commonRow1132, commonRow550, commonRow71, commonRow72, commonRow73, commonRow408, commonRow74, commonRow409, commonRow551, commonRow413, commonRow77, commonRow414, commonRow78, commonRow416, commonRow80, commonRow640, commonRow418, commonRow554, commonRow555, commonRow83, commonRow86, commonRow423, commonRow89, commonRow90, commonRow425, commonRow1829, commonRow426, commonRow91, commonRow93, commonRow96, commonRow97, commonRow926, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow105, commonRow429, commonRow108, commonRow430, commonRow431, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow113, commonRow115, commonRow434, commonRow117, commonRow119, commonRow1527, commonRow1135, commonRow121, commonRow122, commonRow643, commonRow1830, commonRow1219, commonRow1831, commonRow439, commonRow128, commonRow1296, commonRow443, commonRow563, commonRow136, commonRow138, commonRow565, commonRow708, commonRow143, commonRow144, commonRow450, commonRow649, commonRow451, commonRow150, commonRow1748, commonRow152, commonRow712, commonRow154, commonRow155, commonRow156, commonRow159, commonRow160, commonRow884, commonRow652, commonRow932, commonRow1140, commonRow165, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow656, commonRow183, commonRow574, commonRow575, commonRow657, commonRow186, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow577, commonRow463, commonRow578, commonRow200, commonRow464, commonRow787, commonRow465, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow722, commonRow209, commonRow791, commonRow211, commonRow724, commonRow480, commonRow220, commonRow1749, commonRow1832, commonRow222, commonRow223, commonRow225, commonRow1787, commonRow726, commonRow1833, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow586, commonRow587, commonRow1834, commonRow1835, commonRow1836, commonRow1837, commonRow1838, commonRow1839, commonRow1840, commonRow1841, commonRow1842, commonRow1843, commonRow1844, commonRow1845, commonRow1846, commonRow1847, commonRow1848, commonRow1849, commonRow1850, commonRow1851, commonRow1852, commonRow1853, commonRow1854, commonRow1855, commonRow1856, commonRow510, commonRow1857, commonRow1858, commonRow1859, commonRow1860, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1828, commonRow325, commonRow326, commonRow1171, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534]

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

end MartonPFR.Certificate.Branch41.R5
