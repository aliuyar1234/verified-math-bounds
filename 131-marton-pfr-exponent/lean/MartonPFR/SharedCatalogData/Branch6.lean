import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch6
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

open Convexity

namespace MartonPFR.Certificate.Branch6.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,643,119,96,229,30,111,5,105,275,403,60,171,84,172,24,15,25,19,9,283,284,210,26,27,28,8,29,3,437,438,439,645,22,639,98,446,447,448,454,294,145,455,456,405,457,458,459,453,460,252,20,450,426,449,462,62,110,461,463,464,465,130,295,186,128,368,396,135,224,46,108,151,178,691,160,155,68,70,156,72,73,35,471,120,86,473,88,478,477,39,480,124,380,381,382,44,476,479,101,102,66,103,100,274,481,4,498,490,14,16,113,57,55,114,59,116,42,485,69,122,466,486,488,81,80,93,126,127,45,491,492,493,692,693,694,131,132,64,133,139,140,141,497,223,117,138,561,557,547,538,542,452,548,412,413,406,158,390,226,500,154,91,157,47,38,501,502,503,504,655,656,657,658,659,143,505,427,61,546,540,534,541,196,350,675,683,166,173,474,227,475,90,509,510,682,514,515,213,181,6,518,520,553,554,668,669,670,392,393,401,402,220,221,526,527,642,529,530,499,531,532,533,535,536,537,539,543,487,544,545,167,550,7,386,387,551,230,451,408,153,232,82,556,555,415,416,239,684,558,441,695,696,685,240,697,698,559,11,245,254,562,257,136,563,565,686,104,566,149,699,251,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,255,258,422,688,256,260,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-62144696253416788761887077032760006023971730474149726368668051716163245966722890062667628807555847452926416361634598585032326172380060191211989181171791311173293059277022898634764992200204722475471395549669591725306193195124674459630729183070714304419160070291636511107786651520519569313178277120029863828450627972444691938238746057736559304382532563980697430006290487048137432862200017848449731481689062483233469417755577790917888150276045107238242566178924512940821263189233222283659635682981509840008571876606956600128845688819997296147709162485434641732445814089460398849036252765309426312081452441476591263766217133706837148587205269120825727090085262258282813069240697303215226713259897388080391375508612941538049765829132269054978183083158093906745318), (1,-1867770004327721759945437863873302427942997002835439696563543138698185824504820407191984043266320075624889786496054165521167817370068992102199157726386993531805528781149204651803734143290598246323052365853468022607026207297458969089297832058740733594201599530259414375275607682388574662775943119993782420924737611657548573337016404284368852938926664997452541472046611685922732429715202730063082285716726803581120861326310572321114772014381509577711947001014538171501196440433076486508995825520437511000575720980977653774951151609673582450696735941133070779603941877755471917941631080320146570849723740610002407948534762427689278914545822809290285508199643488718595481658392992741914479117274533777849661888250565801594738915202881987987356880205359778344983), (0,1583736953131167792585034831728363392780676429360111277312630109432131231106603342993981714516625385220683474740886093002947653514599440933214349859744740769475150013601988695496443415554591140036590651415639330765143035569169144826005737536494207887820085629036100958918013450225277304232323292616056253601001902681083424891825507279861686823254117091885822488308668236001867430891009637515374251639891797914291947091232585492421527177534813108909310037189148757806261956349232055546568507589195571143969529650942472352159858657979235518124407401094157397317087656005022126270838012254535499901486749775023279751964925011096610581053688042137986745948400494362175999538349126238116708745782805379782199111070385263321016283986384370675361844395202572900000)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow4, commonRow6, commonRow370, commonRow537, commonRow8, commonRow538, commonRow539, commonRow371, commonRow9, commonRow376, commonRow10, commonRow12, commonRow13, commonRow378, commonRow379, commonRow15, commonRow16, commonRow540, commonRow381, commonRow18, commonRow19, commonRow20, commonRow21, commonRow22, commonRow23, commonRow541, commonRow25, commonRow385, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow36, commonRow37, commonRow543, commonRow393, commonRow39, commonRow40, commonRow44, commonRow45, commonRow544, commonRow545, commonRow546, commonRow46, commonRow47, commonRow48, commonRow49, commonRow50, commonRow51, commonRow52, commonRow53, commonRow547, commonRow548, commonRow57, commonRow60, commonRow62, commonRow403, commonRow549, commonRow404, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow550, commonRow71, commonRow73, commonRow74, commonRow409, commonRow76, commonRow412, commonRow551, commonRow77, commonRow552, commonRow416, commonRow80, commonRow82, commonRow553, commonRow554, commonRow555, commonRow83, commonRow422, commonRow86, commonRow88, commonRow556, commonRow89, commonRow424, commonRow91, commonRow93, commonRow557, commonRow95, commonRow96, commonRow97, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow433, commonRow110, commonRow111, commonRow112, commonRow113, commonRow115, commonRow558, commonRow117, commonRow435, commonRow559, commonRow118, commonRow119, commonRow560, commonRow121, commonRow561, commonRow439, commonRow440, commonRow128, commonRow129, commonRow562, commonRow563, commonRow136, commonRow564, commonRow565, commonRow142, commonRow566, commonRow567, commonRow148, commonRow152, commonRow154, commonRow155, commonRow156, commonRow158, commonRow160, commonRow568, commonRow569, commonRow570, commonRow455, commonRow164, commonRow166, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow571, commonRow172, commonRow173, commonRow174, commonRow175, commonRow572, commonRow176, commonRow573, commonRow183, commonRow574, commonRow575, commonRow458, commonRow186, commonRow576, commonRow187, commonRow189, commonRow191, commonRow194, commonRow195, commonRow196, commonRow197, commonRow198, commonRow577, commonRow578, commonRow200, commonRow464, commonRow203, commonRow204, commonRow205, commonRow466, commonRow206, commonRow579, commonRow580, commonRow581, commonRow582, commonRow583, commonRow208, commonRow209, commonRow211, commonRow584, commonRow213, commonRow217, commonRow218, commonRow219, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow251, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow272, commonRow273, commonRow274, commonRow275, commonRow277, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow586, commonRow587, commonRow588, commonRow589, commonRow590, commonRow591, commonRow592, commonRow593, commonRow594, commonRow595, commonRow596, commonRow597, commonRow598, commonRow599, commonRow600, commonRow601, commonRow602, commonRow603, commonRow604, commonRow605, commonRow606, commonRow607, commonRow608, commonRow609, commonRow610, commonRow510, commonRow611, commonRow612, commonRow613, commonRow614, commonRow615, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow340, commonRow341, commonRow342, commonRow620, commonRow526, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow534, commonRow624, commonRow625, commonRow626, commonRow627, commonRow628]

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

end MartonPFR.Certificate.Branch6.R5
