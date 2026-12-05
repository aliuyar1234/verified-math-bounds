import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch34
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
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special39
import MartonPFR.ResolvedData.Special40
import MartonPFR.ResolvedData.Special41
import MartonPFR.ResolvedData.Special42
import MartonPFR.ResolvedData.Special46
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special56
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special66
import MartonPFR.ResolvedData.Special67
import MartonPFR.ResolvedData.Special69
import MartonPFR.ResolvedData.Special70
import MartonPFR.ResolvedData.Special71

open Convexity

namespace MartonPFR.Certificate.Klbranch34.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,22,19,190,528,104,44,142,50,85,105,275,379,3,26,643,119,96,71,68,69,229,30,111,5,403,60,24,15,25,9,283,284,210,27,28,8,29,526,773,174,645,639,449,450,451,452,453,426,448,446,460,405,457,447,458,459,252,462,62,110,186,368,224,561,427,531,546,155,70,156,72,73,539,534,541,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,101,102,66,103,98,100,274,481,47,699,501,646,91,112,4,498,490,537,545,122,90,123,124,77,761,762,547,45,491,492,493,20,455,128,692,108,129,693,466,694,131,132,64,133,487,130,139,140,141,117,138,412,413,143,144,84,14,171,165,752,46,227,49,145,390,226,500,776,777,154,557,558,544,538,38,502,503,486,504,158,135,80,505,61,533,540,196,350,166,172,173,175,176,177,37,508,474,475,509,510,795,796,797,514,515,178,519,518,520,389,391,521,7,392,393,220,221,553,256,554,739,529,530,295,499,396,532,535,536,488,542,543,222,548,167,550,681,523,525,408,230,401,402,242,495,415,416,113,551,208,232,555,684,695,696,559,261,254,257,565,566,248,461,251,160,571,570,578,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], [(2,-519039866330168403031904140357979586498956820759138204755345922429057901200086060084927418650866096487942775524785956292505721872705097103341097517136203844178533019489802725846051662189413112544685812164611126250973720519499506391811171702914817294337581339577821584195087226234736809776768891709324787931082397437105274149900335494170786370526609932864856050495268271133485975453864764985229852669377548507376796580795338555019457858341349718055693865982474752341311552800600876800651311931275275712187614108094635361777481067913728849689713286018987363286952373653144179419472225108880087048326375821657663777643208529879905330151926568406470866364935136), (1,-303393308206119165215464522968991424110265828649503852710143600572825261857972050002572416498231850580187977173590021790455272874671755556393172769494923780251908470839459622516684026928792794919399168987806236730289690705473177710227191451460328116618519019013639110310315564496017490322650675793258942763275617567221536699465383776521471014049415453957434529699010593205856199821854399460728292844310983726180818889247248987594080878769240025273806458686027844143435057734846690556594750024332956016925848511738800164758141951449447709570806233897579640956564538653629964888678227511974234151275368617395085362537467713584122129071621874390865910269973417), (0,81935872605729481785782567403401608833489825904490488509394354040352645140260473822166262533063173206573694043321143756207155604178605445290852136338830219587499666623903753175123182528811518383616824516199959819989749650206185846124140562378545853717422969392358990359372471222243749300322582762419386741982842129351296890430090875085287500138814188835584622613007865868943912644126964348866657170510770288166307686058344678145622102894970994901351407556212457872769395365958171364962068925740123366317323103675592998005321548310717402355367315228011877108428134935005991737747387692077409408903227617338904611344540701349286777969073659512827422081291875)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow633, specialRow3, specialRow708, specialRow527, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow355, specialRow10, specialRow357, specialRow358, specialRow14, specialRow1631, specialRow16, specialRow17, specialRow18, specialRow19, specialRow21, specialRow22, specialRow26, specialRow27, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow35, specialRow531, specialRow367, specialRow891, specialRow38, specialRow42, specialRow1152, specialRow840, specialRow996, specialRow46, specialRow47, specialRow49, specialRow1602, specialRow997, specialRow52, specialRow1198, specialRow641, specialRow535, specialRow53, specialRow54, specialRow771, specialRow844, specialRow56, specialRow373, specialRow59, specialRow60, specialRow772, specialRow642, specialRow63, specialRow64, specialRow67, specialRow379, specialRow380, specialRow68, specialRow540, specialRow999, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow74, specialRow1351, specialRow712, specialRow643, specialRow386, specialRow544, specialRow1603, specialRow545, specialRow77, specialRow82, specialRow951, specialRow716, specialRow548, specialRow391, specialRow718, specialRow774, specialRow392, specialRow90, specialRow849, specialRow91, specialRow394, specialRow395, specialRow95, specialRow1695, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow119, specialRow648, specialRow120, specialRow400, specialRow720, specialRow554, specialRow555, specialRow123, specialRow558, specialRow650, specialRow406, specialRow723, specialRow409, specialRow1379, specialRow901, specialRow1696, specialRow414, specialRow140, specialRow1697, specialRow142, specialRow902, specialRow417, specialRow786, specialRow568, specialRow1698, specialRow151, specialRow655, specialRow152, specialRow154, specialRow156, specialRow658, specialRow571, specialRow427, specialRow959, specialRow724, specialRow431, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow1607, specialRow575, specialRow440, specialRow578, specialRow167, specialRow442, specialRow1608, specialRow170, specialRow665, specialRow172, specialRow173, specialRow580, specialRow175, specialRow179, specialRow181, specialRow182, specialRow183, specialRow1202, specialRow187, specialRow189, specialRow456, specialRow192, specialRow668, specialRow582, specialRow195, specialRow460, specialRow463, specialRow584, specialRow196, specialRow199, specialRow1005, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow1609, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow1610, specialRow265, specialRow266, specialRow268, specialRow269, specialRow271, specialRow478, specialRow272, specialRow591, specialRow593, specialRow1665, specialRow1699, specialRow1700, specialRow1667, specialRow1668, specialRow1669, specialRow1701, specialRow1671, specialRow1702, specialRow1673, specialRow1703, specialRow1675, specialRow1704, specialRow1705, specialRow1706, specialRow1679, specialRow1680, specialRow1681, specialRow1707, specialRow1683, specialRow1708, specialRow1709, specialRow1686, specialRow1687, specialRow298, specialRow1710, specialRow1689, specialRow1711, specialRow1691, specialRow304, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow1189, specialRow507, specialRow314, specialRow1110, specialRow1191, specialRow315, specialRow316, specialRow317, specialRow318, specialRow1626, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow343, specialRow344, specialRow1627, specialRow625, specialRow1712, specialRow1713, specialRow1714]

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

end MartonPFR.Certificate.Klbranch34.R5
