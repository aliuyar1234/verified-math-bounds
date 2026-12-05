import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch45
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
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special80
import MartonPFR.ResolvedData.Special81
import MartonPFR.ResolvedData.Special82

open Convexity

namespace MartonPFR.Certificate.Klbranch45.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,9,19,130,142,50,85,784,239,98,5,135,644,3,71,68,69,229,30,111,24,15,25,283,284,210,26,275,27,28,8,437,438,439,22,44,440,645,105,639,446,447,448,449,450,451,454,460,458,459,453,252,426,462,561,557,536,538,61,427,537,540,461,463,464,465,294,145,295,180,223,186,368,224,89,466,467,468,469,46,108,151,178,691,29,73,539,542,35,471,120,86,473,88,39,380,381,382,101,102,66,103,486,488,549,14,84,16,113,545,155,156,122,60,274,481,490,81,80,93,126,127,532,477,45,491,492,493,62,546,110,4,498,139,140,141,117,138,412,403,413,143,144,37,146,147,148,787,246,247,650,651,702,390,226,500,653,654,154,47,38,501,502,503,504,124,476,479,655,656,657,658,659,474,674,505,533,452,547,534,541,20,196,350,535,171,172,166,173,227,475,795,796,797,386,387,514,515,165,518,520,801,392,393,91,82,401,402,788,790,220,221,529,530,396,543,487,544,548,167,550,405,675,523,525,408,7,119,70,96,230,100,553,554,555,792,219,244,679,680,720,415,416,551,104,208,528,55,153,237,238,232,642,556,114,683,181,684,57,706,705,558,240,559,90,11,241,455,254,562,257,685,564,565,441,686,566,791,699,149,258,251,687,242,160,531,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,259,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2], [(2,-2709440345324445155639095412706174889329531216570756450132807237148304950084263235262817794290621744438160058013585085812405610809213339171629283799505426354823403105703965832451613879016898202822389955460535821078153721561818118044958673143663655629689234898180369777087377279622192935898138261520845776281484471804046960658215621338138331471287170498896698731492337804023288065798331603227981843975731959050241012084107004552496056596792281940257895356940034329366953204322704702857003062083695068918316489212547369440690172890422532010818394368628457895568775609127390631191968917500730532298017214333765813279245422826882188529322267553230), (1,-122532686319298207049694567822472533662286558736927826728574841100503703705954818447126092498237530345050385520046868865111013992735480383100448963697037564040611581930735292003467261366254689596795679441959634686911343533678712399915477589951720326822873031843819760002345519024075376970175014149290463834770459632795381243298936736482433719802465680723266032079927198183186973152145675139281264337761969256097225442903702604571418114605607829552870512564854699462156210551408061576742853973987220822639455478260446461481883140957357370327853008066555778816255067729542993957383171468098479976518625747604243095327416163343761603891862398304), (0,97552048164513609653705094986910838655365097315592949089696953915157300859587391389392660102245988252085916498936690024442430235661367875462165957098466701136814622063973962319969712699947913774574731891205835680626187630933946042725889270483030273654517945390160228911392692036945259659506046903839709089397382075990290989129663333398083218546712151371939757401851695982537037752081368317929407814123207285383463996698641383903064855455615185116472606184876302728367590430569971455858432109104215462299734901626862022223702770326214181665920964170963549063950078415292568747429760187499272159431427704731766830072130203044933823839955458775)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow2, specialRow3, specialRow352, specialRow4, specialRow353, specialRow5, specialRow528, specialRow766, specialRow7, specialRow8, specialRow9, specialRow356, specialRow357, specialRow13, specialRow358, specialRow15, specialRow1631, specialRow17, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow943, specialRow1756, specialRow1489, specialRow23, specialRow361, specialRow362, specialRow26, specialRow27, specialRow28, specialRow364, specialRow30, specialRow838, specialRow31, specialRow32, specialRow35, specialRow367, specialRow43, specialRow44, specialRow996, specialRow46, specialRow47, specialRow841, specialRow51, specialRow371, specialRow998, specialRow52, specialRow842, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow374, specialRow375, specialRow376, specialRow377, specialRow63, specialRow378, specialRow67, specialRow380, specialRow1042, specialRow68, specialRow381, specialRow382, specialRow69, specialRow383, specialRow847, specialRow897, specialRow72, specialRow1490, specialRow384, specialRow1934, specialRow74, specialRow386, specialRow545, specialRow76, specialRow77, specialRow78, specialRow82, specialRow951, specialRow389, specialRow391, specialRow774, specialRow1935, specialRow89, specialRow91, specialRow394, specialRow549, specialRow94, specialRow396, specialRow95, specialRow96, specialRow97, specialRow552, specialRow98, specialRow105, specialRow397, specialRow107, specialRow111, specialRow112, specialRow114, specialRow118, specialRow119, specialRow648, specialRow120, specialRow400, specialRow401, specialRow123, specialRow558, specialRow130, specialRow405, specialRow650, specialRow406, specialRow651, specialRow410, specialRow782, specialRow133, specialRow136, specialRow411, specialRow413, specialRow561, specialRow138, specialRow1936, specialRow563, specialRow139, specialRow1534, specialRow653, specialRow142, specialRow954, specialRow417, specialRow418, specialRow568, specialRow788, specialRow655, specialRow420, specialRow657, specialRow422, specialRow154, specialRow423, specialRow156, specialRow158, specialRow1954, specialRow161, specialRow427, specialRow429, specialRow959, specialRow432, specialRow163, specialRow164, specialRow433, specialRow165, specialRow436, specialRow437, specialRow438, specialRow439, specialRow440, specialRow441, specialRow167, specialRow1955, specialRow442, specialRow445, specialRow664, specialRow1956, specialRow171, specialRow447, specialRow172, specialRow173, specialRow906, specialRow666, specialRow449, specialRow450, specialRow174, specialRow451, specialRow179, specialRow180, specialRow452, specialRow181, specialRow581, specialRow183, specialRow454, specialRow186, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow457, specialRow960, specialRow458, specialRow583, specialRow195, specialRow461, specialRow462, specialRow463, specialRow464, specialRow584, specialRow196, specialRow1957, specialRow465, specialRow466, specialRow200, specialRow201, specialRow1005, specialRow1836, specialRow855, specialRow467, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow471, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow250, specialRow251, specialRow253, specialRow254, specialRow255, specialRow472, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow261, specialRow263, specialRow265, specialRow266, specialRow267, specialRow268, specialRow474, specialRow475, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow273, specialRow592, specialRow732, specialRow1958, specialRow1959, specialRow735, specialRow736, specialRow1960, specialRow1961, specialRow1962, specialRow740, specialRow1963, specialRow1964, specialRow743, specialRow1965, specialRow1966, specialRow746, specialRow1967, specialRow1968, specialRow748, specialRow1969, specialRow1970, specialRow751, specialRow1971, specialRow1972, specialRow754, specialRow298, specialRow1973, specialRow756, specialRow1974, specialRow1975, specialRow505, specialRow304, specialRow305, specialRow306, specialRow307, specialRow506, specialRow310, specialRow311, specialRow936, specialRow507, specialRow314, specialRow508, specialRow315, specialRow316, specialRow317, specialRow319, specialRow320, specialRow321, specialRow323, specialRow509, specialRow325, specialRow1829, specialRow510, specialRow511, specialRow328, specialRow329, specialRow512, specialRow330, specialRow513, specialRow514, specialRow515, specialRow516, specialRow517, specialRow334, specialRow335, specialRow1976, specialRow337, specialRow518, specialRow339, specialRow340, specialRow341, specialRow519, specialRow520, specialRow521, specialRow522, specialRow760, specialRow761, specialRow706, specialRow764]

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

end MartonPFR.Certificate.Klbranch45.R5
