import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch13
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
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common39
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common41

open Convexity

namespace MartonPFR.Certificate.Branch13.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,643,119,96,19,5,135,139,171,172,229,30,111,84,105,275,403,60,9,283,284,210,26,27,28,8,29,526,44,700,645,22,639,98,446,447,448,449,450,451,452,453,426,454,294,145,455,456,405,457,458,459,460,252,20,462,701,518,561,557,536,538,461,463,464,465,130,295,3,223,186,128,368,224,46,108,151,178,691,155,68,70,156,72,73,35,471,120,86,473,88,39,380,381,382,476,477,478,479,480,101,102,66,103,274,61,4,533,498,534,542,699,38,646,502,47,501,62,535,110,490,14,15,16,113,57,55,114,59,116,537,545,69,122,427,540,481,90,37,647,648,81,80,93,126,127,539,547,532,45,491,492,493,129,693,466,694,131,132,64,133,487,497,160,140,141,25,117,138,412,413,143,144,499,390,226,500,154,91,157,503,486,504,124,655,656,657,658,659,505,546,541,196,350,166,702,173,174,175,176,177,474,227,475,509,510,514,515,516,517,181,642,7,520,389,391,392,393,401,402,220,221,553,256,554,739,519,529,530,692,396,531,488,543,222,544,674,548,167,550,675,408,193,194,195,556,551,239,230,720,24,153,232,82,708,104,709,681,683,246,650,555,415,416,684,558,441,695,696,240,685,697,698,242,261,559,11,245,562,257,136,565,686,566,248,149,251,687,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,254,258,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2], [(2,-749290829957508546596770337789452374316974164460816734921739246674777430476822131448243790283650800304687514180574529756946935680875288028796119130893610656414763399452645646478959158969800143864735676010111940174980780733538313971089898215843950216434569823410491213475592376221508088153470733184360562532625491983028921453209380421062860047036889908701260349451453743228294753735368964616020061115668663526690508644079363488564134603843769335363982658300077652071413868267435147846909544664387082121514008594754260741683372051970835108269346543648063223043647133119580716375279582554289735027319753522361591782813056715551075300041671147641373728624244066751211717593046204848075754277852931418092099862889025408407124210467851408664014), (1,-97172705065121030972354462727607680177601343876938817680681305221118948087305512094013145520331703872675657755703907714983013019104307930426425176302584280660119566935516108698125009054183776596174593066893987372026550434438915148663931130571724625481600256935920397030406679491071663789627765938418085052743633030842511081117474997075187854832224015315923119043600570266228570568568848732434232631736238230147617240159821904923462027453676488013664112112358046535582129402453736608941603533629109163923271276555088794388665879328058326448947483818840313667015316957932776867007673616934637177723458285838586285671892289601250913022274441419333896869513705994170481466768077130116520725072427891128733504397429068806495240557942846382661), (0,58271969644984683198320024516504997891695877709178585734742819982280687014284811688079784598239344645281155645552163019040695090679429289246941186917634099544152145273447396426260827198902145498373560808556157914347591021708155186733493849814313006942979159969784713825715331092772210975692763142188794135516260572286360541954534596224877355619147068882819702955078868171134096000650674016603296161792837192132547920199294302390533880617661963432499537031400089227233701669354045214870141619605433402576953535290127219307627957087586964372246621288819291343924113732305999573966608058774583165505705730051064138582056298084232880594954866365935820523763279620402792153901050894013051913344129291057798238431892813653652715728152471880460)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow4, commonRow368, commonRow369, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow629, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow12, commonRow13, commonRow378, commonRow14, commonRow379, commonRow15, commonRow16, commonRow381, commonRow631, commonRow827, commonRow19, commonRow20, commonRow968, commonRow21, commonRow384, commonRow541, commonRow385, commonRow26, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow763, commonRow874, commonRow34, commonRow35, commonRow830, commonRow36, commonRow37, commonRow543, commonRow765, commonRow38, commonRow39, commonRow831, commonRow41, commonRow44, commonRow634, commonRow919, commonRow45, commonRow635, commonRow545, commonRow546, commonRow46, commonRow636, commonRow637, commonRow47, commonRow49, commonRow53, commonRow54, commonRow58, commonRow60, commonRow62, commonRow549, commonRow63, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow771, commonRow71, commonRow638, commonRow73, commonRow772, commonRow74, commonRow409, commonRow76, commonRow551, commonRow77, commonRow80, commonRow82, commonRow773, commonRow418, commonRow419, commonRow969, commonRow420, commonRow555, commonRow83, commonRow422, commonRow877, commonRow556, commonRow89, commonRow90, commonRow91, commonRow93, commonRow970, commonRow94, commonRow96, commonRow97, commonRow776, commonRow99, commonRow100, commonRow102, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow113, commonRow114, commonRow434, commonRow558, commonRow117, commonRow119, commonRow777, commonRow121, commonRow971, commonRow123, commonRow124, commonRow126, commonRow972, commonRow440, commonRow443, commonRow779, commonRow131, commonRow973, commonRow135, commonRow136, commonRow138, commonRow565, commonRow148, commonRow711, commonRow150, commonRow152, commonRow974, commonRow975, commonRow155, commonRow156, commonRow715, commonRow160, commonRow651, commonRow932, commonRow653, commonRow164, commonRow166, commonRow786, commonRow717, commonRow654, commonRow167, commonRow168, commonRow169, commonRow170, commonRow171, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow177, commonRow183, commonRow574, commonRow458, commonRow657, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow194, commonRow196, commonRow462, commonRow197, commonRow198, commonRow463, commonRow578, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow468, commonRow583, commonRow208, commonRow209, commonRow791, commonRow211, commonRow212, commonRow213, commonRow214, commonRow215, commonRow217, commonRow218, commonRow219, commonRow220, commonRow976, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow255, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow280, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow586, commonRow587, commonRow977, commonRow978, commonRow979, commonRow980, commonRow981, commonRow982, commonRow983, commonRow984, commonRow985, commonRow986, commonRow987, commonRow946, commonRow988, commonRow989, commonRow990, commonRow991, commonRow992, commonRow993, commonRow994, commonRow995, commonRow955, commonRow996, commonRow997, commonRow998, commonRow999, commonRow510, commonRow1000, commonRow1001, commonRow1002, commonRow1003, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow534, commonRow1004, commonRow1005, commonRow1006, commonRow1007]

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

end MartonPFR.Certificate.Branch13.R5
