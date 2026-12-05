import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch42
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
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77
import MartonPFR.ResolvedData.Special78
import MartonPFR.ResolvedData.Special79

open Convexity

namespace MartonPFR.Certificate.Klbranch42.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,427,7,8,17,12,18,142,50,85,105,275,379,3,26,792,93,81,643,119,96,71,68,69,24,15,25,19,9,283,284,210,27,28,22,44,440,526,30,700,60,645,639,446,447,448,449,450,451,405,457,458,459,453,460,252,62,110,396,462,701,518,461,463,464,465,20,186,128,368,5,224,46,108,151,178,691,155,70,156,72,29,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,452,426,534,542,548,47,699,501,646,111,91,112,14,84,16,113,114,55,116,122,90,123,124,61,274,540,481,490,80,126,127,539,532,45,491,492,493,455,692,129,693,466,694,487,130,139,140,141,117,138,412,403,413,143,144,4,498,499,227,49,145,390,226,500,154,38,502,503,486,504,158,505,546,547,541,196,350,533,535,166,165,675,683,171,172,454,98,702,173,37,508,474,475,509,510,408,682,514,515,213,181,389,391,392,393,82,401,402,220,221,527,519,642,529,530,295,531,536,488,538,543,222,544,545,167,550,655,551,230,100,516,517,553,554,555,537,229,239,720,556,415,416,153,232,708,104,709,520,681,246,650,684,557,558,441,695,696,559,242,261,561,254,562,257,685,563,565,686,566,256,248,251,570,578,598,609,571,579,445,593,594,597,585,584,588,587,595,596,574,575,599,600,591,592,601,602,603,604,605,606,607,608,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-1863920603974978628100688904778142958407138568067066181189702737653797524686812021211575508369748245960157239684519903981684858727612659990043786835298575797628896091767102365523199120625590221207808747746855406203633986212025509654962137670886679438887348522941881977098243696160574296601103188716489900283202092124593673268933721259438856760979704248771863956149909288850794384461446521068492783799884035185386486759512702778244333366775597738360221085359455621602310526887127337705835776463215712693084819569256739538915185287962133197406972000478912283289116235742599277195564891214407594840492171993734708584090999719195865974229237971686382730595467479080979353096), (1,-1790594943953272772342847595279456338378130827871455000516662536095047493590724916127950125395395472490969532834283477994388441496269747845643240305195107459040456743963658098779989565183121602209698831049928133391617011371982732161207540092237522798207292686610169765853503803094165580255472448258444720594158221763930893050342146863337388756147018470723432792166861701117379504127093262783522478611595120874713304569708557973563322902940093285064969656942278267455868877516325178182408914752451328421367528421262197554973955010360214411925194967861032573124069302909977605782224857030135684380825444559246498530741735887473205149837153211248348296343633525800092738380), (0,320531030458121848869932397326417111368065050460779024544638817734651503454973008234714941008602995489345965570877231183644856001586004130785457285696630951981817228065684968400141443589501622731955194279445607948683086499961110948267868992511675506629555020644253275130509069181924662171751935931826607544805059562291404996720286161870543877632139893737753030522639909278596751114112260957228395510071545379474166001817889495222418259984136950097767970455658490308827361775765721976286089843117880509766636162641923707135805076474221880860527807671149008428622717184112994710459070799159309850019016110850763405419691297550823302755071326225776410617682480132918175625)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow632, specialRow351, specialRow3, specialRow708, specialRow526, specialRow527, specialRow5, specialRow766, specialRow7, specialRow8, specialRow356, specialRow529, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow19, specialRow836, specialRow21, specialRow22, specialRow530, specialRow23, specialRow638, specialRow27, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow892, specialRow368, specialRow42, specialRow1152, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow998, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow771, specialRow56, specialRow373, specialRow59, specialRow60, specialRow61, specialRow538, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow847, specialRow897, specialRow72, specialRow1490, specialRow1664, specialRow73, specialRow542, specialRow384, specialRow543, specialRow74, specialRow643, specialRow386, specialRow544, specialRow75, specialRow387, specialRow76, specialRow77, specialRow79, specialRow81, specialRow82, specialRow951, specialRow773, specialRow548, specialRow391, specialRow392, specialRow91, specialRow395, specialRow549, specialRow94, specialRow95, specialRow775, specialRow1080, specialRow719, specialRow96, specialRow97, specialRow552, specialRow99, specialRow101, specialRow104, specialRow397, specialRow106, specialRow107, specialRow647, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow648, specialRow120, specialRow399, specialRow401, specialRow554, specialRow557, specialRow125, specialRow1875, specialRow1082, specialRow649, specialRow650, specialRow1199, specialRow1200, specialRow410, specialRow133, specialRow901, specialRow138, specialRow1001, specialRow414, specialRow653, specialRow142, specialRow565, specialRow147, specialRow417, specialRow788, specialRow420, specialRow657, specialRow423, specialRow156, specialRow571, specialRow572, specialRow1318, specialRow573, specialRow430, specialRow959, specialRow432, specialRow574, specialRow163, specialRow164, specialRow435, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow442, specialRow663, specialRow665, specialRow172, specialRow173, specialRow906, specialRow580, specialRow175, specialRow179, specialRow180, specialRow452, specialRow181, specialRow581, specialRow182, specialRow183, specialRow185, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow193, specialRow668, specialRow796, specialRow582, specialRow195, specialRow463, specialRow196, specialRow197, specialRow199, specialRow1203, specialRow730, specialRow467, specialRow1801, specialRow1877, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1837, specialRow589, specialRow1569, specialRow1878, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1879, specialRow1880, specialRow1881, specialRow1871, specialRow1882, specialRow1883, specialRow1884, specialRow1885, specialRow1886, specialRow1887, specialRow1888, specialRow1889, specialRow1890, specialRow1891, specialRow1892, specialRow1893, specialRow1894, specialRow1895, specialRow1896, specialRow1897, specialRow1898, specialRow1899, specialRow1900, specialRow298, specialRow1901, specialRow1902, specialRow1903, specialRow1904, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow621, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625]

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

end MartonPFR.Certificate.Klbranch42.R5
