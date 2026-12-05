import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch61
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
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special43
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special73
import MartonPFR.ResolvedData.Special83
import MartonPFR.ResolvedData.Special84
import MartonPFR.ResolvedData.Special86
import MartonPFR.ResolvedData.Special87
import MartonPFR.ResolvedData.Special88
import MartonPFR.ResolvedData.Special89
import MartonPFR.ResolvedData.Special90
import MartonPFR.ResolvedData.Special91
import MartonPFR.ResolvedData.Special93
import MartonPFR.ResolvedData.Special95
import MartonPFR.ResolvedData.Special97
import MartonPFR.ResolvedData.Special99
import MartonPFR.ResolvedData.Special100

open Convexity

namespace MartonPFR.Certificate.Klbranch61.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,278,26,829,520,7,8,142,50,85,105,275,379,3,643,119,96,19,5,135,24,15,25,9,283,284,210,27,28,182,139,171,526,44,30,773,174,645,22,639,446,447,448,449,450,451,452,453,426,459,558,458,405,457,460,252,62,110,224,490,462,274,61,536,533,561,557,538,455,692,427,531,546,155,68,70,156,72,18,12,29,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,98,100,60,481,47,699,501,646,111,91,112,14,84,16,113,807,122,466,486,488,130,90,123,124,186,77,761,762,396,45,491,492,493,693,694,69,140,141,117,138,412,403,413,143,144,108,406,129,158,4,498,46,227,49,145,390,226,500,776,777,20,128,154,38,502,503,504,80,505,540,415,392,816,368,196,350,166,165,173,37,508,474,475,509,510,408,172,514,515,731,732,178,519,518,553,554,407,642,389,391,82,220,221,530,295,499,532,534,535,537,539,541,542,543,222,487,544,545,547,548,167,550,571,529,230,401,402,516,517,17,665,666,667,551,416,232,229,862,681,555,239,454,684,104,695,696,559,242,261,254,257,565,566,256,248,461,251,160,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-156275310283075421555313779298467654124428137338482845558291565709539097660510608576194731683826924934030947344247956770820596853102828621158199528450808630078466869730741170210962528293734591677193236224629469736153160044944157483052270760891944132860693066540743658064868724526900452816097031320172519289607130588898773423254477192704823268334523741495970372459977152597520169715559898663892884525705016429700184832814925371707297846512440550716778281683209223651141878253867520775957927275060729569258042687235750324265434160034762029040869399052284306429897820318971983267154877809096405494320807761744835904507247368406053468392387597632704), (1,-87822669310482051626609106346154218256775711264855327080974351544344723180647561098369253517997891276882628095478990191352328255821102977736925147803086128369675933114825189411009209562489001576106215197423518440962002482825862559893260000734701201487216374644318605152018675995856121048235950801329701635041194726217693998532863599176437931661978649413852483061488214433427792636753460192875526798831973002237095288195072053992249984280326065587104866859050920447906143235822049554509703616361884061365607467760123731268479193190053049889473579183780137127665508888909956826673135707004514985423011606660618705932116920274901832247467782366962), (0,24383529146469623999695710142234902326017768865180604277632104484299596259705445501993440189408172035059983284312407914588632498643835306475183586262598645118745952414393649031764691826448073392382964985066963286827964261980098378601987750750568259949876354118552550954086573572725948655915797317549412267168439248183296173391632903534601032763490616343626341027204920166254834701137760675954001688590994051561690204727841760234446831911354573843207823846185844510289503754483166796470047151438822744663899721483492294062656801112945795293192036755598093501560807483323103990293686403922098685191528348031689794452416546252941166159554232246875)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow2006, specialRow1, specialRow3, specialRow708, specialRow527, specialRow4, specialRow766, specialRow7, specialRow8, specialRow1237, specialRow10, specialRow357, specialRow13, specialRow358, specialRow14, specialRow942, specialRow16, specialRow17, specialRow18, specialRow19, specialRow2343, specialRow2377, specialRow21, specialRow22, specialRow1755, specialRow943, specialRow639, specialRow995, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow38, specialRow42, specialRow1152, specialRow44, specialRow46, specialRow945, specialRow946, specialRow49, specialRow1602, specialRow370, specialRow52, specialRow535, specialRow56, specialRow373, specialRow59, specialRow60, specialRow896, specialRow1153, specialRow2093, specialRow61, specialRow642, specialRow63, specialRow64, specialRow1717, specialRow67, specialRow380, specialRow68, specialRow69, specialRow846, specialRow1718, specialRow72, specialRow1664, specialRow73, specialRow950, specialRow1351, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow75, specialRow2028, specialRow76, specialRow77, specialRow2031, specialRow547, specialRow81, specialRow82, specialRow2168, specialRow2034, specialRow548, specialRow391, specialRow718, specialRow87, specialRow2195, specialRow392, specialRow395, specialRow549, specialRow95, specialRow97, specialRow552, specialRow776, specialRow99, specialRow100, specialRow102, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow118, specialRow1421, specialRow119, specialRow648, specialRow120, specialRow554, specialRow2345, specialRow402, specialRow1044, specialRow650, specialRow2170, specialRow723, specialRow1199, specialRow2378, specialRow783, specialRow414, specialRow2379, specialRow1118, specialRow2285, specialRow147, specialRow417, specialRow567, specialRow2380, specialRow2099, specialRow151, specialRow154, specialRow156, specialRow424, specialRow789, specialRow426, specialRow2232, specialRow2101, specialRow2102, specialRow1318, specialRow1425, specialRow162, specialRow163, specialRow434, specialRow2138, specialRow435, specialRow165, specialRow436, specialRow437, specialRow578, specialRow442, specialRow446, specialRow1608, specialRow663, specialRow665, specialRow172, specialRow173, specialRow906, specialRow580, specialRow175, specialRow179, specialRow181, specialRow667, specialRow907, specialRow189, specialRow456, specialRow192, specialRow193, specialRow668, specialRow194, specialRow582, specialRow583, specialRow195, specialRow460, specialRow463, specialRow584, specialRow196, specialRow1005, specialRow961, specialRow468, specialRow220, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow244, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow2381, specialRow1665, specialRow2382, specialRow2383, specialRow2384, specialRow2385, specialRow2386, specialRow2387, specialRow2388, specialRow2389, specialRow2390, specialRow2391, specialRow1676, specialRow2392, specialRow2393, specialRow2394, specialRow2395, specialRow2396, specialRow2397, specialRow2398, specialRow1684, specialRow2399, specialRow2400, specialRow2401, specialRow2075, specialRow2402, specialRow2403, specialRow2404, specialRow2405, specialRow2079, specialRow2080, specialRow308, specialRow309, specialRow2127, specialRow311, specialRow312, specialRow2338, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow2082, specialRow2083, specialRow317, specialRow2129, specialRow1626, specialRow2084, specialRow700, specialRow320, specialRow2339, specialRow623, specialRow2340, specialRow2085, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow2086, specialRow2087, specialRow336, specialRow2341, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1661, specialRow1693, specialRow1694]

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

end MartonPFR.Certificate.Klbranch61.R5
