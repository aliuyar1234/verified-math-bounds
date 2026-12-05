import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch39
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
import MartonPFR.ResolvedData.Special47
import MartonPFR.ResolvedData.Special48
import MartonPFR.ResolvedData.Special49
import MartonPFR.ResolvedData.Special50
import MartonPFR.ResolvedData.Special51
import MartonPFR.ResolvedData.Special53
import MartonPFR.ResolvedData.Special57
import MartonPFR.ResolvedData.Special59
import MartonPFR.ResolvedData.Special62
import MartonPFR.ResolvedData.Special65
import MartonPFR.ResolvedData.Special71
import MartonPFR.ResolvedData.Special75
import MartonPFR.ResolvedData.Special76
import MartonPFR.ResolvedData.Special77

open Convexity

namespace MartonPFR.Certificate.Klbranch39.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,22,19,190,528,104,44,142,50,85,784,239,98,3,792,93,81,643,119,96,5,135,71,68,69,229,30,111,105,275,403,60,24,15,25,9,283,284,210,26,27,28,8,526,821,440,645,639,446,447,448,405,457,451,449,460,252,454,62,110,396,459,458,561,557,536,538,537,461,463,464,465,294,130,295,20,186,128,368,224,46,108,151,178,691,427,531,546,155,70,156,72,29,73,452,426,539,534,450,541,35,471,120,86,473,88,478,477,39,480,124,380,381,382,476,479,822,555,4,535,462,101,102,66,103,453,548,47,699,501,646,91,112,14,84,16,113,114,55,116,122,90,123,61,274,540,481,490,80,126,127,547,45,491,492,493,129,693,466,694,131,132,406,64,133,487,139,140,141,117,138,412,413,143,144,158,498,499,702,227,49,145,390,226,500,223,154,38,502,503,486,504,505,533,196,350,165,166,675,683,171,172,167,173,174,175,176,177,37,508,474,475,509,510,408,682,514,515,518,520,553,554,407,389,391,455,521,392,393,401,402,220,221,529,530,692,532,488,542,543,222,544,545,550,655,681,780,781,7,551,823,556,230,208,153,232,82,824,825,415,416,684,558,441,695,696,242,261,559,254,562,257,685,563,565,686,566,149,248,251,570,578,571,579,445,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1], [(2,-81430772527524954374766563413864628921284782342045558360929748162984104609826835321640227693146430518734326404484053076659479997610367474986215561870648706998409038911301062456279781843929555665675658267835561581991422860851485864320499923242910387860257489826679888820353003793226801836631469161566043491753248333245525912120626554529225044217975853011480980119858373697032309211910147404342765788999024022712007470527435384646342005351953332596655505636059678161771090088756254460367259237375513774851476139383000393036911671694363402829360565704346484721726078432724367886622052233664086107162662245300556647386730033456838690861827853824081433526933104694409395415903781661088244347806), (1,-67326574665820724482208819346518300667330778918985566944609724424363724766002937882328147890224369486738185636139405394882307500323058163649756825024005255659051819274668699128798357254198315675047110663600987179597682916345225257952035601448601727411532174604637780426984091368659201957395921379022264621269938006003823328303371665139471426402006967074966363989813434244335679942594987402587535222537894552918288090588216107460575535880302156419229306087133817130693162248664290072311050357776628679980737482858532103495631029283485690312636149391775900844298459759961185539610573574126281248531712690681074987185981895884232440143049654683268892134088926660486491684488604333219211422148), (0,13779599351643438474032225796088935307943640585930560558010680846636522031058320220155330402624222453623838828430302035594197196073708628176198808022516280740490077621154009352767294849288157807738158082877969749967058902334149674423681421284418093221940415237116405074560052420436045791818244481761408683110072720546426953764378691679901172494972142678984837872290490606836017002681640264186465404979022305390411601765464249110641990824955825665062547412188681256378936767698571391520820505523481691029174613189986754197162693484692974377223773089488494891087234390644351279777924465364194569801252639861178095376714546048774885919279546673902733747315760497186566287881785079987058790000)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow351, specialRow633, specialRow3, specialRow352, specialRow526, specialRow527, specialRow4, specialRow5, specialRow528, specialRow6, specialRow766, specialRow7, specialRow8, specialRow1715, specialRow1148, specialRow357, specialRow13, specialRow16, specialRow17, specialRow19, specialRow637, specialRow836, specialRow22, specialRow943, specialRow1489, specialRow23, specialRow24, specialRow638, specialRow27, specialRow364, specialRow995, specialRow29, specialRow30, specialRow366, specialRow839, specialRow31, specialRow32, specialRow1239, specialRow35, specialRow531, specialRow1716, specialRow890, specialRow367, specialRow368, specialRow42, specialRow1152, specialRow44, specialRow533, specialRow46, specialRow47, specialRow49, specialRow841, specialRow51, specialRow371, specialRow997, specialRow52, specialRow641, specialRow535, specialRow536, specialRow53, specialRow54, specialRow771, specialRow843, specialRow56, specialRow373, specialRow59, specialRow60, specialRow1153, specialRow61, specialRow538, specialRow377, specialRow642, specialRow63, specialRow1832, specialRow67, specialRow380, specialRow68, specialRow69, specialRow383, specialRow846, specialRow72, specialRow73, specialRow542, specialRow384, specialRow543, specialRow385, specialRow74, specialRow712, specialRow643, specialRow386, specialRow544, specialRow75, specialRow387, specialRow77, specialRow79, specialRow81, specialRow82, specialRow951, specialRow716, specialRow548, specialRow391, specialRow774, specialRow87, specialRow392, specialRow90, specialRow91, specialRow395, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow553, specialRow100, specialRow105, specialRow397, specialRow107, specialRow647, specialRow110, specialRow111, specialRow398, specialRow112, specialRow114, specialRow115, specialRow120, specialRow401, specialRow720, specialRow555, specialRow402, specialRow125, specialRow127, specialRow1082, specialRow1834, specialRow405, specialRow649, specialRow406, specialRow1719, specialRow410, specialRow1379, specialRow414, specialRow140, specialRow142, specialRow565, specialRow419, specialRow655, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow1835, specialRow658, specialRow571, specialRow425, specialRow959, specialRow724, specialRow1721, specialRow1722, specialRow162, specialRow163, specialRow164, specialRow165, specialRow437, specialRow575, specialRow440, specialRow577, specialRow578, specialRow446, specialRow169, specialRow663, specialRow1427, specialRow665, specialRow172, specialRow173, specialRow580, specialRow175, specialRow179, specialRow180, specialRow452, specialRow181, specialRow581, specialRow453, specialRow182, specialRow185, specialRow1202, specialRow187, specialRow1279, specialRow189, specialRow455, specialRow456, specialRow192, specialRow795, specialRow668, specialRow796, specialRow582, specialRow728, specialRow195, specialRow462, specialRow463, specialRow584, specialRow196, specialRow197, specialRow199, specialRow1836, specialRow1203, specialRow730, specialRow218, specialRow1801, specialRow961, specialRow468, specialRow1006, specialRow220, specialRow1837, specialRow1569, specialRow1007, specialRow1008, specialRow221, specialRow222, specialRow1009, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow1010, specialRow239, specialRow240, specialRow241, specialRow243, specialRow856, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow262, specialRow263, specialRow265, specialRow266, specialRow268, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow592, specialRow593, specialRow1838, specialRow1839, specialRow1840, specialRow1841, specialRow1842, specialRow1843, specialRow1844, specialRow1845, specialRow1846, specialRow1847, specialRow1848, specialRow1849, specialRow1850, specialRow1851, specialRow1852, specialRow1853, specialRow1854, specialRow1855, specialRow1856, specialRow1857, specialRow1858, specialRow1859, specialRow1860, specialRow298, specialRow1861, specialRow1862, specialRow1863, specialRow1864, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow312, specialRow313, specialRow507, specialRow314, specialRow1190, specialRow1110, specialRow1191, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow332, specialRow333, specialRow702, specialRow1192, specialRow335, specialRow336, specialRow829, specialRow624, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow345, specialRow625, specialRow1865, specialRow1866]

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

end MartonPFR.Certificate.Klbranch39.R5
