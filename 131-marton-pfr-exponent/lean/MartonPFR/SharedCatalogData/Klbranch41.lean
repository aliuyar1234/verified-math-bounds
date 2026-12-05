import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch41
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
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special45
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special60
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special78
import MartonPFR.ResolvedData.Special79

open Convexity

namespace MartonPFR.Certificate.Klbranch41.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,22,19,190,528,104,44,142,50,85,643,119,96,71,68,69,9,26,27,785,60,5,105,275,403,24,15,25,283,284,210,440,645,639,446,447,448,452,453,426,405,457,451,449,458,459,460,252,450,62,110,396,462,461,463,464,465,186,368,224,46,108,151,178,691,155,70,3,156,72,30,29,73,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,548,47,699,501,646,111,91,112,14,84,16,113,57,55,114,59,116,122,90,123,124,61,427,274,540,481,490,81,80,93,126,127,45,491,492,493,129,693,466,694,487,130,139,140,141,497,223,117,138,412,413,143,144,4,498,227,49,145,390,226,500,154,38,502,503,486,504,158,505,8,546,20,196,350,533,535,166,165,675,683,454,98,702,239,167,171,172,173,37,508,474,475,509,510,514,515,705,706,707,518,520,389,391,208,455,521,392,393,818,10,82,522,523,524,525,526,527,401,402,657,828,220,221,28,529,530,295,499,692,531,532,536,488,538,542,543,222,544,545,547,550,655,551,537,7,230,100,552,516,517,553,554,555,229,720,682,556,415,416,153,232,408,684,558,557,561,441,11,695,696,559,242,261,254,562,257,685,563,565,686,566,256,248,251,570,578,598,609,571,579,445,593,594,597,585,584,588,587,595,596,574,575,599,600,591,592,601,602,603,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-466065410780190139798612389278925754948961971172160603767655344694935030361802797536704891582600318593305095327338751252834306810503606558708193450605615516888829870229696122641662114941343358904104146082226021813962156020094949536526332731971193067467800905460252632643255275985816091246482583022193547462348629486694612914960136346714671375893579471194093261282248161793307199446125848737024021248987409112854855248313124365121282796962273999910125634984790705053512510785338349896055658437428390295064456538947512891686654611227364268840078960685178314969834879854460125700583549271549707302193889534418211033664721473680899760939791645269952382520399861117653843242), (1,-446513835278330061017823712951240224291832976866504680473279657927256939676456269062565164596797918542335128783632068774215884981804228473406481501257517174683061916123603919199139075920604257303103093685518812073816866534372142650249947499830060031031066647754902003760539384413992654806747145997491256951644976747466976939650069113238709387963560790911153727362496063455886559327249230931589840790145699689819198428034115037428326134601575042480380985379274206446188373347924406767502355626865410083764980722545037581841095002156560162320300424776844790027414795959533527792202436282397818567481361619934788682804566513221853105186642885791620964799703723129202002864), (0,80132749587217137371928615429339122929316148603224564845280530579806677593351853335445320671531353229374871378165452174680151705083194139130355113198592076667557152899475208347394357300487649622638988261350938423246456372190917538673508035173763732157269241156114789885507280411018872651775538883451566306122705846681677904304238306423791113043208923380601925588608315102597606649228763666894039319650129544793336002639860647042533400407518814426951480135187184097900199085343611413020678951672132108788086925642488423375193000626727618815676985094198633429486497829759596433688965826051662167361846295326260900883918630145155355333352725076570286383190210832111690000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow633, specialRow3, specialRow527, specialRow5, specialRow354, specialRow6, specialRow766, specialRow7, specialRow356, specialRow357, specialRow13, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow20, specialRow836, specialRow21, specialRow22, specialRow23, specialRow26, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow368, specialRow42, specialRow1152, specialRow44, specialRow640, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow52, specialRow641, specialRow535, specialRow771, specialRow56, specialRow57, specialRow373, specialRow59, specialRow60, specialRow61, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow72, specialRow1490, specialRow1664, specialRow73, specialRow542, specialRow543, specialRow385, specialRow74, specialRow1351, specialRow643, specialRow386, specialRow544, specialRow387, specialRow644, specialRow76, specialRow77, specialRow81, specialRow82, specialRow951, specialRow83, specialRow548, specialRow391, specialRow774, specialRow392, specialRow1461, specialRow90, specialRow91, specialRow1493, specialRow395, specialRow549, specialRow550, specialRow551, specialRow94, specialRow1874, specialRow95, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow99, specialRow100, specialRow101, specialRow104, specialRow397, specialRow106, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow115, specialRow117, specialRow118, specialRow120, specialRow401, specialRow554, specialRow125, specialRow1875, specialRow126, specialRow779, specialRow1082, specialRow1834, specialRow405, specialRow650, specialRow407, specialRow1199, specialRow1200, specialRow410, specialRow133, specialRow1001, specialRow414, specialRow653, specialRow142, specialRow654, specialRow565, specialRow417, specialRow1876, specialRow655, specialRow1497, specialRow152, specialRow420, specialRow657, specialRow423, specialRow156, specialRow157, specialRow571, specialRow791, specialRow427, specialRow959, specialRow574, specialRow163, specialRow164, specialRow435, specialRow165, specialRow437, specialRow438, specialRow576, specialRow904, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow445, specialRow446, specialRow170, specialRow665, specialRow172, specialRow173, specialRow906, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow453, specialRow185, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow194, specialRow796, specialRow582, specialRow583, specialRow195, specialRow463, specialRow196, specialRow197, specialRow199, specialRow854, specialRow1203, specialRow730, specialRow1801, specialRow1877, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1837, specialRow1569, specialRow1878, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1879, specialRow1880, specialRow1881, specialRow1871, specialRow1882, specialRow1883, specialRow1884, specialRow1885, specialRow1886, specialRow1887, specialRow1888, specialRow1889, specialRow1890, specialRow1891, specialRow1892, specialRow1893, specialRow1894, specialRow1895, specialRow1896, specialRow1897, specialRow1898, specialRow1899, specialRow1900, specialRow298, specialRow1901, specialRow1902, specialRow1903, specialRow1904, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow621, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625]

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

end MartonPFR.Certificate.Klbranch41.R5
