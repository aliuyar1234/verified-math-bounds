import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch14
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
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special44

open Convexity

namespace MartonPFR.Certificate.Klbranch14.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,19,5,135,71,68,69,229,30,111,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,29,645,22,639,446,447,448,452,453,426,454,405,457,451,449,458,459,460,252,239,462,461,463,464,465,3,130,223,186,368,224,46,108,151,178,691,561,427,531,546,155,70,156,72,73,450,539,541,35,471,120,86,473,88,39,294,380,381,382,44,476,477,478,479,480,101,102,66,103,534,548,793,794,62,4,535,110,14,84,16,113,57,55,114,59,116,537,545,122,466,486,488,139,171,182,786,61,274,540,481,490,81,80,93,126,127,547,532,45,491,492,493,129,693,694,131,132,64,133,497,806,498,140,141,117,138,412,413,143,144,787,165,752,145,390,226,500,154,557,558,544,538,47,38,501,502,503,504,124,655,656,657,658,659,474,674,505,533,20,196,350,166,675,683,167,172,173,174,175,176,177,227,475,408,386,387,514,515,213,181,193,194,195,90,509,518,520,553,554,407,455,521,392,393,401,402,220,221,526,527,10,529,530,295,499,692,396,536,542,543,222,487,550,780,781,556,551,119,98,96,230,100,702,208,720,91,7,153,232,82,681,246,650,555,415,416,684,104,441,695,696,240,559,685,697,698,37,242,261,11,245,562,257,136,565,686,566,248,699,149,687,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,251,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,2], [(2,-13983439170631241767662436014640820426739884177451974690412044848131530282474167002985162476289474754027137065947983839652780919042353845041658621096551184704182713425175721281406232177663130199495825098367777773666078837300028135190493872022198270845368228417528771417936471697972979714530542685962004602616556077424301896521884042020735831891750780907619808640876193448762074938952124303624707215870089773554494453197201175590070725408603453633279272617232328418908581536187620930440762690400996720610109607778646018460834340955068712738921272263921746247035329823894551332219259444159517813328608221271156495160734742561893600212895996328844514419574111314762501620957626346512112), (1,-2071359198186903789152436767859848819827765759852975441535024520141472201303848395953579294050249743247679642418535368694334437145041171878768986480928993161441212237499451291738152268248037217301430020234831501259038722990409924445258949128548855609382941844923408897223407301385984432429150004510099963479282750665302874226919657895436269126205307869186986151234488244901329070251135058897787943733011266351378183820909045684157110984930803550049361141255309355497427633140716979864895981899236173173218421535653550383568425673149692557519459435774270665041960720636062051601654007458232039775439392930577177024864548692544928056256629580039927297706457627001901458225341129913767), (0,1184105127636237746338833111060848082651994087241571042174465116452623498796764631667672344060834678498590437313882777227223899648442346105166237647047831849711856564962898125423389187129840245284454352475475085425602689246803267121451676303704190987253209227735300920252838115653027023702033123039085425707130010958029461187875628502097237761122296062231908776204629706577813280881400074508764561709959012296339526252935148305014582593896015103279020831654228728999882825218690990624785672142241615232068870304824079894299090421400609948309162671927506630440879928197913483097112824813721169031719112142753663956163652849519461467492098737352626882986850331756277059070464449332500)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow4, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow13, specialRow14, specialRow15, specialRow16, specialRow17, specialRow18, specialRow19, specialRow637, specialRow21, specialRow23, specialRow362, specialRow26, specialRow27, specialRow364, specialRow995, specialRow29, specialRow30, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow368, specialRow532, specialRow893, specialRow44, specialRow640, specialRow996, specialRow46, specialRow47, specialRow946, specialRow369, specialRow841, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow53, specialRow54, specialRow894, specialRow843, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow375, specialRow772, specialRow63, specialRow67, specialRow379, specialRow380, specialRow1042, specialRow68, specialRow381, specialRow382, specialRow69, specialRow383, specialRow846, specialRow847, specialRow72, specialRow73, specialRow542, specialRow898, specialRow74, specialRow712, specialRow386, specialRow75, specialRow387, specialRow644, specialRow77, specialRow78, specialRow546, specialRow82, specialRow951, specialRow389, specialRow716, specialRow773, specialRow390, specialRow548, specialRow391, specialRow774, specialRow87, specialRow90, specialRow91, specialRow94, specialRow95, specialRow775, specialRow1043, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow98, specialRow99, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow120, specialRow401, specialRow720, specialRow557, specialRow125, specialRow1044, specialRow781, specialRow1045, specialRow127, specialRow403, specialRow130, specialRow649, specialRow650, specialRow406, specialRow408, specialRow560, specialRow133, specialRow136, specialRow412, specialRow1046, specialRow140, specialRow653, specialRow564, specialRow144, specialRow1047, specialRow786, specialRow1004, specialRow152, specialRow570, specialRow420, specialRow657, specialRow154, specialRow423, specialRow156, specialRow658, specialRow425, specialRow659, specialRow429, specialRow959, specialRow724, specialRow432, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow438, specialRow904, specialRow577, specialRow578, specialRow441, specialRow167, specialRow442, specialRow794, specialRow170, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow182, specialRow183, specialRow1048, specialRow184, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow194, specialRow582, specialRow729, specialRow797, specialRow462, specialRow463, specialRow584, specialRow197, specialRow465, specialRow466, specialRow585, specialRow199, specialRow1005, specialRow730, specialRow467, specialRow218, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow800, specialRow593, specialRow1049, specialRow1050, specialRow1051, specialRow1014, specialRow1052, specialRow1053, specialRow1054, specialRow1055, specialRow1056, specialRow1057, specialRow1058, specialRow1059, specialRow1022, specialRow1060, specialRow1061, specialRow1062, specialRow1063, specialRow1064, specialRow1065, specialRow1066, specialRow1030, specialRow1067, specialRow1068, specialRow1069, specialRow298, specialRow1070, specialRow1071, specialRow1072, specialRow1073, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow936, specialRow313, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow337, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow1075, specialRow1076, specialRow1077, specialRow1078, specialRow1079]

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

end MartonPFR.Certificate.Klbranch14.R5
