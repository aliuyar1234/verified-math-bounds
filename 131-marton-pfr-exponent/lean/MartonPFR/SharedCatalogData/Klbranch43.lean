import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch43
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
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special63
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special79
import MartonPFR.ResolvedData.Special80

open Convexity

namespace MartonPFR.Certificate.Klbranch43.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,84,487,711,142,50,85,3,792,93,81,643,119,96,71,68,69,9,26,27,785,19,60,5,105,275,403,24,15,25,283,284,210,22,44,440,645,639,446,447,448,449,450,451,452,453,426,460,405,457,458,459,252,462,561,557,536,538,461,463,464,465,294,130,295,186,368,396,224,46,108,151,178,691,8,427,531,546,155,70,156,72,30,29,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,47,699,501,646,111,91,112,4,498,490,14,16,113,114,55,116,537,545,167,122,466,486,488,90,123,124,139,171,182,786,274,489,406,61,540,481,80,126,127,45,491,492,493,129,693,694,62,110,140,141,117,138,412,413,158,246,247,650,651,227,49,145,390,226,500,154,157,38,502,503,504,135,143,505,533,547,534,541,20,196,350,535,165,166,675,683,454,98,702,172,173,37,508,474,475,241,713,509,510,408,682,514,515,213,181,518,520,392,393,82,401,402,220,221,28,526,527,642,529,530,499,692,532,539,542,543,222,544,548,550,655,386,387,7,551,230,100,552,553,554,555,244,679,680,229,147,239,720,556,415,416,153,232,681,684,558,441,695,696,559,242,261,254,562,257,685,563,565,686,104,566,149,248,251,570,578,571,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,455,136,255,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2], [(2,-33244773580652881122859848792313178282424213319706480832062169037000692157111131345445240790247845289871166888635185158830514731562305844055796984284361931581391723038931263395340482206130154915599029375416469436984399091866234331486649453463662125353717580326794385105733424963712901039452249368325813972747818071878984679241994113598973964531640201009893431754530255922314695095027532918267687057357717025278687273428857148096095690330437314581828689116573842207181566569510902287043155167150738840175430034731809805320885070255601806735149835745054388923677123066699921595134033641134861818786138926887529980940526150492560806471350660106553070145499120841661955182653649579586452745555534998), (1,-25983980596183328794030001583277990676515498364360183608312629879689574667312467655072729245519049996029914651826388747441081126656877718220358642860654078731495031992127900192636304621216125306663708916410009099872545071986546487435647538569443320521440668492571121386834361549846912266401492267420020467331049005273641928958993731551119275619813358867694609703190021091850683251137488116111084727820478126266505042785817260428515874913501933093413255693811230835548987265036758467798453720352376467849304688702307476271206300076736899768340573473079670898313984500962321442717350829330867478557399504302739092220553159672026267185634219726108236017514178105060810910452626863437508038137598829), (0,5584406027620586481347670972892669427647815192297681281950257526082902896030639197915114482968850062951224993946495285696693198656942310360434522526401884964424724173347212562760510810064524299650631310940224378938460388163917029596298584390351613629361796565753921546423783402780188060288881990629415471100891693222800641212872428409530249051131447962255101405357491365234410765246701376127186694547663411958091081559392773029065279619272354699880789940921789864914805269740372731817470489289785894876180508240528473976006691819919974450879841749137759688054696479400107386826821832657381165596705695366625127210646798712080178537250392746393090201542039782576688422449924402956345655419703125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow1905, specialRow3, specialRow526, specialRow527, specialRow5, specialRow354, specialRow6, specialRow766, specialRow7, specialRow356, specialRow357, specialRow13, specialRow358, specialRow14, specialRow1631, specialRow16, specialRow17, specialRow18, specialRow19, specialRow21, specialRow943, specialRow23, specialRow24, specialRow26, specialRow1906, specialRow364, specialRow995, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow42, specialRow1152, specialRow840, specialRow44, specialRow533, specialRow996, specialRow1907, specialRow46, specialRow47, specialRow946, specialRow49, specialRow369, specialRow50, specialRow841, specialRow371, specialRow52, specialRow641, specialRow535, specialRow842, specialRow844, specialRow56, specialRow373, specialRow59, specialRow1153, specialRow376, specialRow642, specialRow63, specialRow65, specialRow67, specialRow1795, specialRow380, specialRow68, specialRow999, specialRow69, specialRow383, specialRow846, specialRow847, specialRow897, specialRow72, specialRow1490, specialRow73, specialRow542, specialRow543, specialRow74, specialRow643, specialRow386, specialRow713, specialRow544, specialRow75, specialRow387, specialRow76, specialRow77, specialRow79, specialRow81, specialRow82, specialRow951, specialRow773, specialRow548, specialRow391, specialRow774, specialRow91, specialRow549, specialRow94, specialRow95, specialRow775, specialRow719, specialRow96, specialRow97, specialRow776, specialRow553, specialRow98, specialRow100, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow118, specialRow119, specialRow120, specialRow401, specialRow554, specialRow557, specialRow125, specialRow1082, specialRow130, specialRow405, specialRow649, specialRow650, specialRow406, specialRow407, specialRow408, specialRow410, specialRow133, specialRow412, specialRow561, specialRow138, specialRow1001, specialRow562, specialRow1534, specialRow653, specialRow142, specialRow565, specialRow566, specialRow1908, specialRow417, specialRow418, specialRow788, specialRow420, specialRow657, specialRow154, specialRow423, specialRow156, specialRow157, specialRow571, specialRow958, specialRow1318, specialRow959, specialRow574, specialRow163, specialRow164, specialRow435, specialRow165, specialRow437, specialRow575, specialRow576, specialRow577, specialRow578, specialRow167, specialRow442, specialRow169, specialRow170, specialRow665, specialRow172, specialRow173, specialRow906, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow182, specialRow726, specialRow185, specialRow1202, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow796, specialRow582, specialRow729, specialRow459, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1836, specialRow1203, specialRow467, specialRow1801, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow475, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1802, specialRow1909, specialRow1910, specialRow1911, specialRow1805, specialRow1912, specialRow1913, specialRow1914, specialRow1915, specialRow1916, specialRow1917, specialRow1918, specialRow1919, specialRow1920, specialRow1921, specialRow1922, specialRow1923, specialRow1924, specialRow1925, specialRow1857, specialRow1926, specialRow1927, specialRow1824, specialRow298, specialRow1928, specialRow1826, specialRow1929, specialRow1930, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow1931, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow759, specialRow1865, specialRow1932, specialRow1933]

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

end MartonPFR.Certificate.Klbranch43.R5
