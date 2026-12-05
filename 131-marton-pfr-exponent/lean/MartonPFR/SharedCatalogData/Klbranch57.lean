import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch57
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
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special44
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special68
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special74
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special79
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special94
import MartonPFR.ResolvedData.Special95
import MartonPFR.ResolvedData.Special96
import MartonPFR.ResolvedData.Special97

open Convexity

namespace MartonPFR.Certificate.Klbranch57.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,275,407,520,26,7,8,142,50,85,105,379,3,643,119,96,436,70,19,9,283,284,210,27,28,182,139,171,22,44,440,645,639,446,447,448,452,453,426,459,558,458,405,457,460,252,462,62,110,561,557,536,538,799,97,800,559,45,477,774,479,455,160,692,5,396,135,66,759,224,61,427,531,540,155,68,156,72,18,30,12,29,73,35,471,120,86,473,88,39,294,380,381,382,478,480,101,102,103,274,4,60,533,498,481,534,548,699,38,646,502,37,508,111,91,112,14,15,84,16,113,807,122,90,123,124,186,77,761,762,490,491,492,493,108,129,693,466,694,132,158,487,130,546,69,140,141,25,117,138,412,403,413,143,144,499,47,46,227,49,145,390,226,500,20,128,154,503,486,504,80,505,450,449,547,541,415,392,816,368,196,350,535,165,166,225,222,454,98,702,172,173,474,475,509,510,408,795,796,797,461,464,386,387,526,527,190,514,515,731,732,220,221,529,530,295,532,537,488,539,542,543,544,545,167,550,401,402,553,554,555,501,178,551,230,24,17,232,229,278,862,416,239,684,104,695,696,242,261,254,257,565,566,256,248,251,451,571,570,578,579,445,593,594,764,765,766,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,2,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,2,2,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], [(2,-2650734002479835876005150925290915163432313246279598244111633751601906504802482127753720292732941806059366014404583905686821624230499967934317818646123622533018621778179587825980267660554611153546808570667143805803732352991954121383812950390532923059764107306240042713895733235535067546997429476266841676492395952983028662117771125007109621871880323310550309258157230112781404327345987980548957715162775769876650233344866152109407384164333816639064344001666089222936360285751029207810549423690541697143870738811283079687995127948397168656192649442422637493535837208296404183168019604199413422471019363885079752456848004107368754218270744740813721641698657206620488928598913416), (1,-1677163878364123551410674469352386216979060373440411264633135202415121320612390384739641487959571642108806520448975347086059843607255696341208919880912699413555541023885209853294078124727484517163554609198197148349018764953588706679707835297564225341161080222125374407931073697020420811507960752859795302987544174274299264211954611145868656267375090805805840455496301392859798258932114266515798712329786404463962884050208615577400499888625197675152526621517767831951476221510697513487953959334347493346587177646141337728098124587991254547230112137581966133856881600797605917727280047175201643736455278630252077279821392438821411209290931376938696032950987684272649193412600219), (0,426513225081703166788964332228424452398687194404418176580737618777589304730439815069173993276020178951436445827590516365372282786982280820151016998213271752957501268175526233234618179743256738316082156126295558462228878539121339320429696709637652946713257225780834280200164097755416281884235792468395729911783674652686074603839385046395226490582791652034510121350462321539208912426182011092017430786812226055615256854680566918112519858666755805202011700863484236059199424803055780067667725371014608412209607373163277825710511416691387423815530123484448174127346365150694479541602961987701655141445784683431251314255001008527431678828184531391164188128683534628559504540069125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2166, specialRow1, specialRow3, specialRow708, specialRow527, specialRow1147, specialRow7, specialRow8, specialRow1237, specialRow356, specialRow1148, specialRow357, specialRow13, specialRow14, specialRow942, specialRow16, specialRow18, specialRow19, specialRow359, specialRow21, specialRow22, specialRow943, specialRow709, specialRow363, specialRow889, specialRow710, specialRow2312, specialRow1906, specialRow365, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow2313, specialRow38, specialRow368, specialRow40, specialRow41, specialRow1152, specialRow44, specialRow46, specialRow945, specialRow49, specialRow1602, specialRow370, specialRow51, specialRow52, specialRow641, specialRow535, specialRow53, specialRow1632, specialRow771, specialRow842, specialRow56, specialRow373, specialRow59, specialRow60, specialRow538, specialRow642, specialRow63, specialRow1717, specialRow67, specialRow68, specialRow69, specialRow897, specialRow1718, specialRow72, specialRow1490, specialRow73, specialRow711, specialRow543, specialRow950, specialRow74, specialRow386, specialRow714, specialRow544, specialRow1603, specialRow75, specialRow2028, specialRow545, specialRow387, specialRow78, specialRow2031, specialRow715, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow717, specialRow548, specialRow89, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow99, specialRow100, specialRow101, specialRow102, specialRow104, specialRow105, specialRow397, specialRow107, specialRow110, specialRow111, specialRow112, specialRow114, specialRow115, specialRow118, specialRow1421, specialRow648, specialRow120, specialRow399, specialRow130, specialRow2314, specialRow2170, specialRow723, specialRow410, specialRow133, specialRow2257, specialRow2135, specialRow145, specialRow2285, specialRow147, specialRow567, specialRow568, specialRow419, specialRow570, specialRow1833, specialRow2286, specialRow153, specialRow156, specialRow1799, specialRow424, specialRow789, specialRow790, specialRow2258, specialRow2101, specialRow2102, specialRow1425, specialRow428, specialRow574, specialRow163, specialRow434, specialRow2138, specialRow435, specialRow165, specialRow436, specialRow437, specialRow904, specialRow578, specialRow442, specialRow446, specialRow1608, specialRow665, specialRow173, specialRow906, specialRow666, specialRow725, specialRow580, specialRow175, specialRow179, specialRow181, specialRow453, specialRow182, specialRow667, specialRow188, specialRow907, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow960, specialRow582, specialRow463, specialRow196, specialRow798, specialRow1005, specialRow588, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1760, specialRow1761, specialRow1762, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow593, specialRow2315, specialRow2316, specialRow2317, specialRow1767, specialRow2318, specialRow2319, specialRow1807, specialRow2320, specialRow1809, specialRow2321, specialRow2322, specialRow2323, specialRow2324, specialRow2325, specialRow1815, specialRow2326, specialRow1817, specialRow2327, specialRow2328, specialRow2329, specialRow2330, specialRow2331, specialRow2332, specialRow1823, specialRow2333, specialRow2075, specialRow2334, specialRow2335, specialRow2336, specialRow2337, specialRow2079, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2338, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow2082, specialRow2083, specialRow317, specialRow2129, specialRow1626, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow2340, specialRow2085, specialRow325, specialRow1829, specialRow510, specialRow328, specialRow329, specialRow330, specialRow1074, specialRow701, specialRow332, specialRow333, specialRow2086, specialRow2087, specialRow336, specialRow2341, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1792, specialRow1831, specialRow2342]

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

end MartonPFR.Certificate.Klbranch57.R5
