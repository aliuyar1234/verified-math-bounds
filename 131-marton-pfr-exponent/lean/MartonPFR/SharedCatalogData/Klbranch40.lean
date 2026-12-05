import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch40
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
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special78

open Convexity

namespace MartonPFR.Certificate.Klbranch40.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,3,792,93,81,643,119,96,19,5,135,71,68,69,9,26,27,785,60,62,4,64,105,275,403,24,15,25,283,284,210,22,44,440,645,639,446,447,448,449,450,451,452,453,426,460,405,457,458,459,252,110,396,561,557,536,538,537,461,463,464,465,186,368,224,46,108,151,178,691,8,427,531,546,155,70,156,72,30,29,73,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,535,462,101,102,66,103,98,100,548,111,91,112,14,84,16,113,114,55,116,122,90,123,124,139,171,182,786,61,274,540,481,490,80,126,127,547,45,491,492,493,20,455,128,692,129,693,466,694,131,132,406,133,487,130,140,141,117,138,412,413,143,144,158,498,499,47,227,49,145,390,226,500,154,38,501,502,503,486,504,505,533,196,350,165,166,675,683,172,173,174,175,176,177,37,508,474,475,509,510,408,514,515,213,181,518,520,389,391,521,392,393,82,401,402,220,221,28,526,527,529,530,295,532,488,542,543,222,544,545,167,550,655,551,7,230,552,516,517,553,554,555,229,682,556,415,416,153,232,681,684,441,695,696,559,242,261,254,562,257,685,563,558,565,686,104,566,149,248,699,251,570,578,571,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1], [(2,-60918172666738280028428199604663314376483338310118251165411837812104914883459614011896925002157439042151147615248161624701149977933808520981852637874058208262717434635951114204296469457593244052208117228733553221091368156084028431883946058153169086426002359847841404844666301034408909823192718584860303212555598366557009523610563273736262456674500229500193960687818371354707211289677738781679582773326467391647676058431513253206875147995372116602966683224729696640820047145675412144579103072359488371416928068680424313287059495211215812856656357518576535049838993076244638170240987073605652924091741970803410274262031935620380593930991845636046662960643942110951315280262311470320), (1,-53858479961443670870617804561874090084444849280348051336584728812374718143807781016923995342644623670069461923907814288354921450404906511464627214472387437909688668054313761281759642181238221252834362207349550367173399586175860482300135057702917140254168607013052593383084975751819289482254879422276288741271274349500110096243904392539471242636406595626364564661475686500385197016397378901292765598235105754743986353751665035530771375863689337188457465158626407452796524913862981927397300362292796184651859428573785395951295918584795094799199123289468044119730934416088606855143731558926442524302550639080281961914190232571646676909717638859266679689403649486781079585872566068623), (0,10400172906835438201661085559349999719695637514672364546472679305639860553954101002496683518160741550180050427429921679812307057584868962488280238166326474113359374758315225761510375062926139852417533837706627066007486317608466917233904922717159192087128351910814932093867678917169008669893363930440868087489892757775269255830340558116617132609522443512896585296732679775182227566860995920024294144840865083547925546013949277755829950854029297937448994320431383655726996395542334946361327218654514800433234129311322127627950908892781529519929386845168402220221248938371646750333671476364584452314263099301236349860033671393346539546660291645852925305441240884558203661313726418750)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow3, specialRow526, specialRow527, specialRow4, specialRow5, specialRow354, specialRow888, specialRow6, specialRow766, specialRow7, specialRow356, specialRow1148, specialRow357, specialRow13, specialRow358, specialRow14, specialRow1631, specialRow16, specialRow17, specialRow18, specialRow19, specialRow1867, specialRow836, specialRow22, specialRow943, specialRow1489, specialRow23, specialRow26, specialRow27, specialRow364, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow890, specialRow367, specialRow891, specialRow368, specialRow1152, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow369, specialRow841, specialRow51, specialRow371, specialRow997, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow536, specialRow53, specialRow54, specialRow771, specialRow843, specialRow56, specialRow373, specialRow59, specialRow60, specialRow1153, specialRow61, specialRow538, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow542, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow75, specialRow387, specialRow76, specialRow77, specialRow82, specialRow951, specialRow716, specialRow773, specialRow391, specialRow774, specialRow392, specialRow90, specialRow91, specialRow395, specialRow549, specialRow94, specialRow95, specialRow775, specialRow96, specialRow97, specialRow552, specialRow100, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow648, specialRow120, specialRow401, specialRow720, specialRow557, specialRow125, specialRow900, specialRow559, specialRow1082, specialRow1834, specialRow404, specialRow405, specialRow650, specialRow406, specialRow407, specialRow408, specialRow1199, specialRow1200, specialRow410, specialRow133, specialRow412, specialRow1001, specialRow414, specialRow1868, specialRow140, specialRow142, specialRow654, specialRow565, specialRow902, specialRow1201, specialRow417, specialRow152, specialRow420, specialRow423, specialRow156, specialRow658, specialRow157, specialRow571, specialRow659, specialRow959, specialRow724, specialRow574, specialRow163, specialRow164, specialRow165, specialRow437, specialRow577, specialRow578, specialRow167, specialRow442, specialRow446, specialRow169, specialRow665, specialRow172, specialRow173, specialRow580, specialRow175, specialRow179, specialRow180, specialRow181, specialRow581, specialRow182, specialRow185, specialRow1202, specialRow907, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow582, specialRow729, specialRow462, specialRow463, specialRow196, specialRow197, specialRow199, specialRow1836, specialRow1203, specialRow1801, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1837, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1869, specialRow1839, specialRow1840, specialRow1870, specialRow1871, specialRow1842, specialRow1843, specialRow1844, specialRow1845, specialRow1846, specialRow1847, specialRow1848, specialRow1872, specialRow1850, specialRow1851, specialRow1852, specialRow1853, specialRow1854, specialRow1855, specialRow1856, specialRow1873, specialRow1858, specialRow1859, specialRow1860, specialRow298, specialRow1861, specialRow1862, specialRow1863, specialRow1864, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1866]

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

end MartonPFR.Certificate.Klbranch40.R5
