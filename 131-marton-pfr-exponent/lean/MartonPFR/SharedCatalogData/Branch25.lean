import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch25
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
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common58
import MartonPFR.ResolvedData.Common59
import MartonPFR.ResolvedData.Common60

open Convexity

namespace MartonPFR.Certificate.Branch25.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,640,3,641,642,27,98,119,643,7,8,17,12,18,142,50,85,96,436,70,19,5,135,171,84,172,229,30,111,62,4,64,60,105,275,403,9,283,284,210,26,28,29,22,44,440,645,639,446,447,448,449,450,451,452,453,426,405,457,460,252,462,110,461,463,464,465,20,186,128,368,224,46,108,151,178,691,155,68,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,274,481,47,699,501,646,14,15,16,113,57,55,114,59,116,537,545,530,69,122,90,37,647,648,490,557,558,427,544,546,81,80,93,126,127,539,547,532,45,491,492,493,455,692,693,466,694,133,487,130,139,140,141,25,117,138,561,538,458,542,548,412,413,143,144,406,158,227,49,129,145,390,226,500,154,230,91,157,38,502,503,486,504,124,505,534,541,196,350,498,675,683,166,173,508,474,475,509,510,408,520,123,514,515,213,181,716,717,407,516,517,6,518,389,391,521,392,393,401,402,220,221,526,527,529,295,499,396,531,533,535,536,488,540,543,222,167,550,655,681,551,553,554,555,71,682,556,82,24,153,232,519,246,650,415,416,454,239,684,459,441,695,696,61,242,261,559,254,562,257,685,565,686,104,566,256,248,251,160,223,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], [(2,-222589942804110986593116748835007059317359395320402645383696796953528562349970446632836414518107987050107864469863103853886784759245130025426133428973911621843238557013516235480095412119878701441985612621491532210740492156722861852757439172714679020245495053785737664529599126487008754318794555611472049914455177838012857374566508696922617334230103960770712705581667788248853352502854934245176860177293317987216826902019911539666942325431968022045960464015432665246853123604665754272238123883144544462174091234830769195231664297277638752592179928311760396380231059955471112154245296776755941555738110459940140649448750125780647680083545598226249053802925794978174313338535968724495028305335883747490121657950465305957687584076841009532834763873828126), (1,-70913346952441363161616940781479291854057015539855081809087586791045545165668548998365804262421547047047749556485607489405718355284509274805253741517874665972790922737722709862601452557985430168502736269309260473356987500481331190815011813116756067067656704695870698858328181184090118345437004251290967853986619114050157096098557980918588596515259682195019410976281586663775076487949945224159086964476422095061715260590046602280248213949678195422637896587658726442859894986311344353452075951166574791361352527514451972716695842881513557651197171987990449837590863831288277763823658789902988379964167752577728574341702786664945755919077067006595265232908901661226497761518835783752889485670660884592134402326108384335582786119350380596006021179090643), (0,27816718192051742655295626526072479862244443156277472516484951716774022982832774849518303167624973638827364364279301662065716238621335431250262356454148230376693957872458626337624114244896630971630659960035631357796966288699075407774066041796612197208147447507094611703419801767773940533939681053170231249320082204164784462622519832741492013510465996963692582333486616545085903426944305819280954866018769490362338290566092504742141194530697771858412866834495684033138032934168128634727148328913009713291288702478090022067410120107765428300947366690302998227673149777440786921299477032058490589145304827731174994194625141018152815675205097343821557091211124028432557552188946193850109858865221729175295852816651710427489964610601916111295219869024600)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow0, commonRow2, commonRow365, commonRow3, commonRow4, commonRow367, commonRow368, commonRow967, commonRow7, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow9, commonRow10, commonRow11, commonRow377, commonRow378, commonRow14, commonRow15, commonRow381, commonRow18, commonRow19, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow33, commonRow35, commonRow37, commonRow543, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow41, commonRow398, commonRow1357, commonRow44, commonRow634, commonRow919, commonRow45, commonRow544, commonRow545, commonRow46, commonRow636, commonRow47, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow54, commonRow547, commonRow548, commonRow769, commonRow1183, commonRow60, commonRow62, commonRow402, commonRow549, commonRow404, commonRow63, commonRow64, commonRow66, commonRow68, commonRow69, commonRow70, commonRow1011, commonRow550, commonRow71, commonRow73, commonRow408, commonRow74, commonRow409, commonRow702, commonRow412, commonRow551, commonRow413, commonRow77, commonRow78, commonRow416, commonRow417, commonRow80, commonRow553, commonRow704, commonRow418, commonRow554, commonRow419, commonRow555, commonRow877, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow91, commonRow93, commonRow557, commonRow96, commonRow926, commonRow98, commonRow99, commonRow100, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow111, commonRow558, commonRow117, commonRow435, commonRow119, commonRow778, commonRow121, commonRow123, commonRow440, commonRow1296, commonRow443, commonRow444, commonRow1359, commonRow131, commonRow135, commonRow1297, commonRow708, commonRow143, commonRow144, commonRow709, commonRow649, commonRow451, commonRow150, commonRow152, commonRow712, commonRow154, commonRow155, commonRow713, commonRow714, commonRow156, commonRow158, commonRow160, commonRow568, commonRow654, commonRow456, commonRow168, commonRow169, commonRow1427, commonRow457, commonRow172, commonRow173, commonRow175, commonRow176, commonRow573, commonRow656, commonRow180, commonRow183, commonRow720, commonRow575, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow191, commonRow192, commonRow195, commonRow196, commonRow197, commonRow198, commonRow463, commonRow203, commonRow204, commonRow205, commonRow206, commonRow467, commonRow659, commonRow790, commonRow660, commonRow580, commonRow722, commonRow209, commonRow211, commonRow584, commonRow724, commonRow661, commonRow220, commonRow222, commonRow223, commonRow224, commonRow225, commonRow726, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow1428, commonRow1429, commonRow1430, commonRow1399, commonRow1400, commonRow1431, commonRow1432, commonRow1433, commonRow1434, commonRow1435, commonRow1436, commonRow1437, commonRow1438, commonRow1439, commonRow1440, commonRow1441, commonRow1442, commonRow1443, commonRow1444, commonRow1415, commonRow1445, commonRow1446, commonRow1447, commonRow510, commonRow1448, commonRow1420, commonRow1449, commonRow1450, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow519, commonRow325, commonRow326, commonRow617, commonRow1089, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow819, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow533, commonRow534, commonRow1423, commonRow1424, commonRow1451, commonRow1452, commonRow1453]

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

end MartonPFR.Certificate.Branch25.R5
