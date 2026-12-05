import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch22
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
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special54
import MartonPFR.ResolvedData.Special55
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57

open Convexity

namespace MartonPFR.Certificate.Klbranch22.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,102,104,44,528,527,526,22,19,190,142,50,85,784,239,98,3,792,93,81,643,119,96,5,135,71,68,69,229,30,111,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,29,18,645,639,446,447,448,449,450,451,405,457,458,459,453,460,252,452,454,462,62,110,561,557,536,538,461,463,464,465,130,223,20,186,128,368,224,46,108,151,178,691,155,70,156,72,12,73,426,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,66,103,542,47,699,501,646,14,84,16,113,114,55,116,537,545,807,122,90,45,466,486,487,488,123,124,139,171,182,786,61,427,274,540,481,490,396,80,126,127,547,532,491,492,493,129,693,694,140,141,117,138,548,412,413,143,144,4,498,499,702,227,49,145,390,226,500,154,38,502,503,504,158,505,546,196,350,165,166,675,683,172,173,37,508,474,475,509,510,682,514,515,518,520,553,554,407,389,391,455,521,392,393,401,402,220,221,529,530,295,692,531,533,535,543,222,544,167,550,655,681,523,525,408,780,781,551,7,91,17,556,230,153,232,82,208,555,415,416,684,558,441,695,696,240,559,242,261,11,245,562,257,685,565,686,566,248,251,160,798,246,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1], [(2,-485698736244566012008300586379396416314832311365992336796714936392968226223459711514954919084670299806211633445705207411966864422238113067162649067179664938982127242048732270420566732853383393822848390131031603174914179741483657529809882762649737053864984721755535560011659393290423945982377676721730649474056510980440559465669154627792249318857913978598021644287995652153321917738632651999113090525572810235580398984859556571278679164391504456023411467255663410918706407639599473741013586195462852094800158605619365295260531201529961031948462196927265146553948611341109256424751659995063108187987074579796477402430331770445960650912239821068232980817329132312877652315139199164747528121765197216459714830), (1,-123231208545283926570254799717413642715707924377937814382418975712857546876439137680191433048654672600767931544467036666824962253790521628749385041554990033318877716603079105211715789726746792414780503760156801723524958322214498786244497239248139998383942329711261850990778998910663497027350807140686561453834727364662001161527142559252898819577661139802367507271334195251343551947552553585953624274334746627106643899469178749204334077941266070183133741214446820618100600129901672961265334048623063868924692159137311927347759105976907268499031671465942418106748813929204179254081577074689007947097854261821382487091006771785138731077930602194353150200202564915965059734742863675053823914692059874445490807), (0,55135898968715744724484239218539189868710586005539651138272805570696164417143587134657901531836956189158538285369933458553488382749352334279478010176688377047709158578571657592812417277455810437373521187947549219892522441621786995209518465802159950017459602161938551679102453909539008670310221010676779744329448280997730829280704243500957146348390564178527136431392589151927118149797683700297657736032607608323201185056215343058521469625768129165143057452078532040053838486320076470467423325379985542086313359232254698436834510232043605764901781865181107821083858942915580695504065631835041533915032633475838341988661500270185014949106284601483112638689256392851339714290261414786530664251798092079565110)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow835, specialRow633, specialRow3, specialRow352, specialRow526, specialRow527, specialRow4, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow357, specialRow13, specialRow358, specialRow16, specialRow17, specialRow18, specialRow19, specialRow359, specialRow637, specialRow21, specialRow22, specialRow943, specialRow23, specialRow362, specialRow638, specialRow27, specialRow364, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow892, specialRow42, specialRow44, specialRow533, specialRow996, specialRow46, specialRow945, specialRow48, specialRow49, specialRow369, specialRow841, specialRow370, specialRow51, specialRow371, specialRow997, specialRow998, specialRow52, specialRow641, specialRow535, specialRow771, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow61, specialRow538, specialRow377, specialRow642, specialRow63, specialRow67, specialRow380, specialRow68, specialRow540, specialRow69, specialRow846, specialRow72, specialRow73, specialRow542, specialRow543, specialRow950, specialRow74, specialRow1351, specialRow643, specialRow386, specialRow544, specialRow387, specialRow77, specialRow79, specialRow547, specialRow81, specialRow82, specialRow951, specialRow548, specialRow774, specialRow87, specialRow392, specialRow90, specialRow91, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow553, specialRow99, specialRow101, specialRow103, specialRow104, specialRow105, specialRow107, specialRow647, specialRow111, specialRow398, specialRow112, specialRow114, specialRow117, specialRow648, specialRow120, specialRow401, specialRow555, specialRow123, specialRow402, specialRow781, specialRow558, specialRow127, specialRow404, specialRow405, specialRow406, specialRow408, specialRow1316, specialRow136, specialRow852, specialRow412, specialRow783, specialRow414, specialRow142, specialRow565, specialRow145, specialRow419, specialRow152, specialRow570, specialRow420, specialRow154, specialRow423, specialRow156, specialRow425, specialRow427, specialRow959, specialRow574, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow441, specialRow442, specialRow446, specialRow170, specialRow665, specialRow447, specialRow172, specialRow448, specialRow173, specialRow906, specialRow580, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow183, specialRow187, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow796, specialRow582, specialRow195, specialRow797, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1005, specialRow586, specialRow730, specialRow218, specialRow587, specialRow588, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow589, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow591, specialRow592, specialRow593, specialRow1320, specialRow1352, specialRow1353, specialRow1354, specialRow1355, specialRow1356, specialRow1326, specialRow1357, specialRow1328, specialRow1358, specialRow1359, specialRow1360, specialRow1331, specialRow1361, specialRow1362, specialRow1334, specialRow1363, specialRow1364, specialRow1365, specialRow1366, specialRow1339, specialRow1367, specialRow1368, specialRow1342, specialRow298, specialRow1369, specialRow1370, specialRow1371, specialRow1372, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow508, specialRow1110, specialRow315, specialRow699, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow336, specialRow703, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1373, specialRow1348, specialRow1349, specialRow1350, specialRow1374]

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

end MartonPFR.Certificate.Klbranch22.R5
