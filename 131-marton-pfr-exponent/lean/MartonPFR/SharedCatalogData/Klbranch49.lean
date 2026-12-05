import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch49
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
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special36
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special38
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special85
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88

open Convexity

namespace MartonPFR.Certificate.Klbranch49.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,278,26,829,520,142,50,85,105,275,379,3,643,119,96,19,5,135,229,30,111,24,15,25,9,283,284,210,27,28,8,29,18,22,44,440,645,639,446,447,448,452,453,426,405,457,458,459,460,252,450,449,454,239,462,62,110,461,463,464,465,655,11,675,114,753,683,186,368,455,692,46,108,151,178,691,155,68,70,156,72,12,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,60,274,481,223,14,84,16,113,656,657,658,801,57,55,59,116,807,122,466,486,488,490,81,80,93,126,127,45,491,492,493,693,694,754,90,487,130,117,138,412,403,413,143,144,787,406,158,4,498,129,145,390,226,500,224,154,121,47,38,501,502,503,504,124,474,674,505,171,139,172,141,20,196,350,166,98,702,173,227,475,509,510,408,860,861,518,526,527,190,514,515,705,706,707,662,663,664,389,391,91,82,401,402,220,221,529,530,295,499,396,531,532,533,534,535,536,537,538,539,540,541,542,543,222,544,545,546,547,816,548,167,550,17,551,230,100,553,554,555,7,720,153,232,862,556,415,392,416,684,104,558,557,561,441,695,696,240,559,61,37,242,261,245,562,257,685,565,686,566,149,248,699,427,251,687,451,160,572,573,574,575,576,577,578,579,568,580,581,582,782,632,631,583,584,585,586,587,588,589,590,591,592,571,570,445,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1], [(2,-1110368653671293370529705014571817416915827233568212115891543721132334095493024857356971633931650150484110398484446303376075222641640263096594141987189182280256420404610847300138540807392570325599618080314211427755902591303173340456560621723593517711948293373499952961763458177621591508123238660267357124557930584676001279850801795930116798833779381320582014652054673990776628230597780246291213915776538636716398349270997065024292874601392118171380139824230468088447610835062083104654546132236193347076793484154392931536353130158706707831866338054890340536053131738450851233561303029454370578025908871435289725618885594961897694910908233698686724439513048722072357640310141002329774), (1,-101359442540462996259221271769305508036445330107430270438668932326666291886898962781089703905120156799183074047567163341568844987103382988606587434645227889465574355653964264806801970807641230136263705476313154383864258423950347106411014600528094889818614368037224988533055254322341179848087549095167276278171189845657912744515648936446722214485308102224519482506935322908456959380845570193610382228864568186157241871556044659507540321690583937924620682743812957894981376510818348303991142591013542322986788541595240909968700780831458891409700079265101771949578917688771287734589823734624366190533264114276591072702250866312291536139455206308038009148541413161316064735092844413944), (0,68475369738301503858333896738072743386227992042894567373337850668698894597715279919184132478514678105218523247212641504103883641051717754329747000528372304402864353666463499097321410805167930337367122369023674786202387171135809507053055070778244531943580716597428168187845333651622410475867256650037870474682042756849417690243917149931080981105843557012180391996649342891194047997519672930262298650325666223624774788261587556159109985319296317865462572580469937621374058446713367038402615940687165796234523097520981140216468017606080149809289012889957049422550329558004716509130278404778458695087162500714331856774408110714048468515280671657812551191908604733692937608396209013750)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2006, specialRow3, specialRow708, specialRow527, specialRow4, specialRow528, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow13, specialRow14, specialRow16, specialRow18, specialRow19, specialRow20, specialRow637, specialRow21, specialRow22, specialRow23, specialRow767, specialRow768, specialRow639, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow2091, specialRow44, specialRow2016, specialRow640, specialRow46, specialRow945, specialRow2092, specialRow51, specialRow371, specialRow52, specialRow535, specialRow770, specialRow771, specialRow373, specialRow59, specialRow60, specialRow375, specialRow1153, specialRow2093, specialRow61, specialRow948, specialRow63, specialRow845, specialRow67, specialRow2094, specialRow380, specialRow1042, specialRow68, specialRow382, specialRow69, specialRow949, specialRow72, specialRow384, specialRow543, specialRow2095, specialRow1351, specialRow386, specialRow544, specialRow75, specialRow387, specialRow644, specialRow76, specialRow77, specialRow2031, specialRow2096, specialRow715, specialRow82, specialRow83, specialRow2034, specialRow548, specialRow391, specialRow952, specialRow774, specialRow392, specialRow394, specialRow395, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow98, specialRow99, specialRow100, specialRow101, specialRow102, specialRow103, specialRow104, specialRow105, specialRow106, specialRow107, specialRow108, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow117, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow401, specialRow402, specialRow2039, specialRow778, specialRow125, specialRow2040, specialRow1045, specialRow649, specialRow650, specialRow410, specialRow2097, specialRow2098, specialRow783, specialRow414, specialRow653, specialRow147, specialRow2099, specialRow420, specialRow657, specialRow154, specialRow423, specialRow156, specialRow2100, specialRow2101, specialRow957, specialRow2102, specialRow1425, specialRow574, specialRow163, specialRow1159, specialRow165, specialRow436, specialRow437, specialRow438, specialRow576, specialRow904, specialRow577, specialRow662, specialRow578, specialRow441, specialRow167, specialRow442, specialRow446, specialRow170, specialRow665, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow666, specialRow579, specialRow1160, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow184, specialRow667, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow960, specialRow582, specialRow583, specialRow195, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow465, specialRow466, specialRow798, specialRow1005, specialRow204, specialRow205, specialRow206, specialRow207, specialRow208, specialRow209, specialRow210, specialRow212, specialRow213, specialRow214, specialRow215, specialRow730, specialRow216, specialRow217, specialRow219, specialRow799, specialRow961, specialRow1006, specialRow220, specialRow221, specialRow222, specialRow223, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow908, specialRow2103, specialRow2104, specialRow2105, specialRow911, specialRow2106, specialRow2107, specialRow2108, specialRow2109, specialRow2110, specialRow2111, specialRow2112, specialRow920, specialRow2113, specialRow2114, specialRow2115, specialRow2116, specialRow2117, specialRow2118, specialRow2119, specialRow928, specialRow2120, specialRow2121, specialRow2122, specialRow2075, specialRow2123, specialRow2124, specialRow2125, specialRow2126, specialRow505, specialRow2079, specialRow305, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow936, specialRow2128, specialRow507, specialRow314, specialRow2081, specialRow2082, specialRow622, specialRow2083, specialRow317, specialRow2129, specialRow2084, specialRow700, specialRow320, specialRow321, specialRow623, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow331, specialRow515, specialRow333, specialRow702, specialRow2086, specialRow2087, specialRow336, specialRow2088, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow2130, specialRow885, specialRow2131, specialRow887]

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

end MartonPFR.Certificate.Klbranch49.R5
