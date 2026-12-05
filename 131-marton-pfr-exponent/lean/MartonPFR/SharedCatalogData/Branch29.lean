import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch29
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
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common56
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65

open Convexity

namespace MartonPFR.Certificate.Branch29.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,643,119,96,19,5,135,139,171,172,229,30,111,84,105,275,403,60,9,283,284,210,26,27,28,8,29,182,22,44,440,526,700,645,639,98,446,447,448,449,450,451,452,453,426,454,405,457,458,459,460,252,462,62,110,701,518,294,130,295,20,186,128,368,224,3,73,35,471,68,120,86,473,88,478,477,39,480,124,380,381,382,476,479,101,102,66,103,100,274,481,47,699,501,646,91,112,537,545,530,155,69,156,122,90,45,466,486,487,488,490,557,558,427,544,546,491,492,493,455,692,108,129,693,694,131,132,64,133,158,140,141,25,117,138,547,542,548,412,413,143,144,14,165,752,145,390,226,500,15,154,46,157,38,502,503,504,80,505,534,541,160,499,223,196,350,4,498,166,173,174,175,176,177,37,508,474,475,49,227,509,510,408,703,704,514,515,213,181,516,517,521,392,393,401,402,220,221,527,10,529,396,531,532,533,535,536,538,539,540,543,222,550,571,758,7,642,551,178,70,230,553,554,555,461,464,208,71,113,24,232,708,104,709,520,415,416,239,684,695,696,61,242,261,559,257,563,565,566,256,248,561,560,251,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,2,1,2,1,2,1,1,2,2,1,2,1,2,1,1,2,1,1,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-145196805882805592539329248811453993801940422701916454679423400754515760995227299246103329154944184234604734009561540556217203504418516698533318540740086021310912745701351717301717551248100856822369812135993307660828309035439972564962980098625510207824982900305310403352819397808812581956187018671323274302889711704990352232432216915557328089017533741830426001961692588834043688930786783002761716903944682138666323684722476151420850712620389157695313992389685433152915302110962279997968564068934363943200588751568262017711767188610727577408678620776016354329495124686192290158878007412769931763217152535275981547565532216671381396245133537408253170730546442630631035786844346784242066), (1,-70408755436229643281235328833601384855827772401798066141410035282589449992868738083934563194841967602178804745613856716769824343535276580962855306287111964603265309488606661332241993609162515300529481271216992596760120434123264629980755422289245500241336337636767330707147180762162253378540859429514738166441939500224761376335904808786063045743060050907823677845189072552420637138136153656693474216306812259283023509808262705886163602247834255307649892885809739768978538028798071123466201124594593374547852617600761537890138389560905653108974100611638034695089773844821135128350353239574496399354318688023537072084821060441751662974319156269120271601958777372746491870706993593825960), (0,21284667900861153889467541350148719495152421519937476659452363728627421950730563117302067473861885563624525767107417256458012583629221951865678354885169775100640945315374808917288042702182390034209467741112705456911834157216493302268706837785719807195124757624814725835502831999403819762066579233444739883225298721971275798385409238460970592425194501071092722586975646137059704713460276650578563397871547376112631164818468680262113807959482110002676065604053892186002678764943715852620497938958748071246056362572605315721322371673211318778702794847460355305534135487112111920784424845027679446702005373626314651066123119773267055415306536327286166455042850682481428217292726168321875)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow4, commonRow368, commonRow369, commonRow967, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow372, commonRow629, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow12, commonRow378, commonRow14, commonRow379, commonRow15, commonRow17, commonRow540, commonRow381, commonRow18, commonRow631, commonRow20, commonRow21, commonRow384, commonRow26, commonRow27, commonRow28, commonRow542, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow35, commonRow1526, commonRow765, commonRow1049, commonRow38, commonRow39, commonRow395, commonRow398, commonRow1357, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow47, commonRow49, commonRow51, commonRow52, commonRow53, commonRow54, commonRow1182, commonRow60, commonRow62, commonRow549, commonRow404, commonRow64, commonRow66, commonRow68, commonRow69, commonRow405, commonRow770, commonRow70, commonRow1011, commonRow924, commonRow73, commonRow772, commonRow408, commonRow1294, commonRow74, commonRow409, commonRow702, commonRow413, commonRow77, commonRow639, commonRow80, commonRow773, commonRow553, commonRow418, commonRow555, commonRow556, commonRow423, commonRow89, commonRow91, commonRow93, commonRow557, commonRow1052, commonRow96, commonRow98, commonRow99, commonRow100, commonRow101, commonRow102, commonRow103, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow430, commonRow109, commonRow642, commonRow433, commonRow111, commonRow115, commonRow117, commonRow777, commonRow560, commonRow1527, commonRow1492, commonRow1520, commonRow561, commonRow644, commonRow440, commonRow128, commonRow129, commonRow1296, commonRow443, commonRow444, commonRow973, commonRow136, commonRow138, commonRow1528, commonRow564, commonRow565, commonRow708, commonRow1012, commonRow709, commonRow929, commonRow1184, commonRow451, commonRow150, commonRow712, commonRow155, commonRow156, commonRow158, commonRow568, commonRow1529, commonRow651, commonRow653, commonRow786, commonRow717, commonRow456, commonRow168, commonRow169, commonRow457, commonRow172, commonRow1530, commonRow174, commonRow175, commonRow573, commonRow656, commonRow183, commonRow657, commonRow186, commonRow187, commonRow191, commonRow192, commonRow462, commonRow197, commonRow199, commonRow200, commonRow464, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow790, commonRow580, commonRow582, commonRow207, commonRow209, commonRow469, commonRow211, commonRow215, commonRow222, commonRow223, commonRow224, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow271, commonRow662, commonRow272, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow285, commonRow1531, commonRow587, commonRow1532, commonRow1533, commonRow1534, commonRow1535, commonRow1536, commonRow1537, commonRow1538, commonRow1539, commonRow1540, commonRow1541, commonRow1542, commonRow1543, commonRow1544, commonRow1545, commonRow1546, commonRow1547, commonRow1548, commonRow1549, commonRow1550, commonRow1551, commonRow1552, commonRow1553, commonRow1554, commonRow510, commonRow1555, commonRow1556, commonRow1557, commonRow1558, commonRow317, commonRow320, commonRow517, commonRow322, commonRow323, commonRow518, commonRow616, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1561, commonRow1562, commonRow1563, commonRow1564, commonRow1565]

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

end MartonPFR.Certificate.Branch29.R5
