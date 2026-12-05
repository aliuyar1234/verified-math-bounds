import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch9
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

open Convexity

namespace MartonPFR.Certificate.Klbranch9.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,84,14,165,66,44,3,142,50,85,784,239,98,105,275,379,26,643,119,96,19,5,135,71,68,69,24,15,25,9,283,284,210,27,28,8,29,18,30,22,440,645,639,443,444,445,446,447,448,449,450,451,405,457,458,459,453,460,252,452,454,462,62,110,461,463,464,465,655,11,675,114,753,683,186,368,224,46,108,151,178,691,561,61,427,531,540,155,70,156,72,12,73,426,539,534,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,103,60,274,481,548,16,113,657,801,93,81,55,792,116,122,90,123,124,490,80,126,127,45,491,492,493,47,222,160,693,466,694,131,132,64,133,656,754,487,130,139,140,141,117,138,412,403,413,111,143,144,4,498,171,752,702,227,49,145,390,226,500,154,557,558,544,538,38,501,502,503,486,504,158,505,546,533,499,223,20,196,350,172,166,173,174,175,176,177,37,508,474,475,509,510,682,514,515,658,213,181,518,520,389,391,392,393,82,220,221,526,527,529,530,295,692,396,532,535,536,537,488,541,542,543,545,180,547,167,550,523,525,748,551,7,182,401,402,553,554,555,17,556,802,246,650,230,803,804,805,408,153,232,229,91,208,129,415,416,684,104,441,695,696,559,685,240,697,698,242,261,245,193,146,562,257,565,686,566,149,248,699,251,568,569,570,571,572,573,574,575,782,632,631,583,584,585,586,587,588,798,578,579,593,594,595,596,597,598,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,455,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,1,1,2], [(2,-103696604358485173211834090156057576155342948719349715171121791025176743087483754266651938438968952674468263760969854526500619886836535093058855034660615178055570522426327699725291134949077285354127561052624093090098334032164229544155964782806131733406170061643517116486697380392556268726054418100038950719575974013766190334733428524968306556459836353822912480303538568907835093343024046551716709972057689127380769162886178124852512439181745652870443891792895948734071861198682488111530298046741235539867071797317885986019617923273689370490319404241878197781101241487391910371419636081109151743898971618086330894142396508558646085537267702684121091988329688796476310771349290028124895067879474130796675660), (1,-6766348926476695854826532097465409441358726394159405588320493285743402164262762918614189744555718849580778806907349803091175995737681342516146348103617152421965384347880028994249613932419305953224171630823953750579960344889277675163797589456559852539813423090868721425654889690114243490338142884612355796900091822886549178841875014740231658502397134632927648203553330919772790199732719408038934038673295319858464838947815084585879175585634816475545378118365768016592408754859985277195594858764749758887326178875575397708077217562381133224877408009346811635491838333933925062007553101126064251721144352971703413414176990316929947188779387417274906704738627378913620182464605029842806758694056858155169379), (0,4997236414942715793477149345506668162447575627767792139655341808999919982940790942054896113611730472733557665439252667513334654496216744690868896601818764587998657439221281543494094454444770212197818032766942713869262753951251205181317089577187514770095018274772496307009650523351682836707814946345707732858773212912318607474274453411786246305686685808964418481530312885352044651628035494584776485215838066510641537525025732568622033239502187914281479785345301100101147732815963648812961702472793155372831425903251133008367136190191545735063558947160295989030630585965224723551873661679515660201453256497594048721056328695757935692145658625495687879636929244186563334865826718727875678139372962559922510)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow765, specialRow3, specialRow352, specialRow708, specialRow527, specialRow4, specialRow5, specialRow766, specialRow7, specialRow8, specialRow355, specialRow356, specialRow357, specialRow11, specialRow12, specialRow13, specialRow358, specialRow16, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow23, specialRow767, specialRow768, specialRow27, specialRow364, specialRow365, specialRow29, specialRow30, specialRow366, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow38, specialRow368, specialRow44, specialRow769, specialRow533, specialRow46, specialRow47, specialRow49, specialRow51, specialRow371, specialRow52, specialRow372, specialRow535, specialRow53, specialRow54, specialRow770, specialRow771, specialRow56, specialRow373, specialRow59, specialRow60, specialRow61, specialRow772, specialRow377, specialRow642, specialRow63, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow69, specialRow383, specialRow541, specialRow72, specialRow384, specialRow543, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow76, specialRow77, specialRow79, specialRow81, specialRow82, specialRow389, specialRow716, specialRow773, specialRow548, specialRow391, specialRow774, specialRow392, specialRow91, specialRow549, specialRow95, specialRow775, specialRow96, specialRow97, specialRow552, specialRow776, specialRow553, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow109, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow116, specialRow117, specialRow118, specialRow648, specialRow120, specialRow121, specialRow401, specialRow720, specialRow123, specialRow777, specialRow402, specialRow778, specialRow779, specialRow780, specialRow781, specialRow404, specialRow405, specialRow408, specialRow723, specialRow651, specialRow410, specialRow782, specialRow136, specialRow783, specialRow414, specialRow563, specialRow140, specialRow564, specialRow143, specialRow565, specialRow784, specialRow785, specialRow147, specialRow567, specialRow786, specialRow419, specialRow787, specialRow788, specialRow420, specialRow154, specialRow423, specialRow156, specialRow658, specialRow424, specialRow789, specialRow790, specialRow791, specialRow427, specialRow792, specialRow724, specialRow431, specialRow432, specialRow574, specialRow793, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow442, specialRow169, specialRow794, specialRow170, specialRow665, specialRow172, specialRow448, specialRow173, specialRow449, specialRow175, specialRow176, specialRow178, specialRow180, specialRow181, specialRow581, specialRow182, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow796, specialRow582, specialRow459, specialRow195, specialRow797, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow465, specialRow199, specialRow798, specialRow203, specialRow204, specialRow207, specialRow208, specialRow209, specialRow211, specialRow586, specialRow212, specialRow215, specialRow730, specialRow216, specialRow217, specialRow587, specialRow799, specialRow468, specialRow220, specialRow221, specialRow222, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow267, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow800, specialRow801, specialRow593, specialRow802, specialRow803, specialRow804, specialRow805, specialRow806, specialRow807, specialRow808, specialRow809, specialRow810, specialRow811, specialRow812, specialRow813, specialRow814, specialRow815, specialRow816, specialRow817, specialRow818, specialRow819, specialRow820, specialRow821, specialRow822, specialRow823, specialRow824, specialRow298, specialRow825, specialRow826, specialRow827, specialRow828, specialRow697, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow698, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow830, specialRow831, specialRow832, specialRow833, specialRow834]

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

end MartonPFR.Certificate.Klbranch9.R5
