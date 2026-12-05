import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch32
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
import MartonPFR.ResolvedData.Common30
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common35
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common40
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common44
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common53
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common59
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common66
import MartonPFR.ResolvedData.Common67
import MartonPFR.ResolvedData.Common68

open Convexity

namespace MartonPFR.Certificate.Branch32.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,102,104,44,528,527,526,142,50,85,105,275,379,3,26,96,19,5,135,171,84,172,229,30,111,9,283,284,210,27,28,29,18,639,22,645,744,745,405,446,447,448,449,450,451,457,458,459,453,460,252,462,62,110,294,130,295,20,186,128,368,477,66,759,224,155,68,70,156,72,12,73,426,539,541,35,471,120,86,473,88,108,47,394,227,395,39,380,381,382,476,478,479,480,101,103,100,60,274,481,699,38,646,502,37,508,91,112,14,15,16,113,537,545,69,122,90,45,466,486,487,488,77,761,762,490,547,491,492,493,129,693,694,132,158,139,140,141,25,117,138,412,403,413,143,144,406,461,145,746,222,4,498,46,49,390,226,500,747,748,154,157,503,504,124,80,505,427,61,546,540,196,350,750,166,173,501,474,475,509,510,703,704,514,515,729,730,705,706,707,516,517,6,181,721,722,178,662,663,664,518,520,553,554,455,521,392,393,522,523,524,525,401,402,220,221,529,530,499,692,396,531,532,533,534,535,536,538,542,543,544,548,167,550,571,551,408,123,230,17,389,677,463,391,678,71,24,232,452,555,415,416,454,239,684,558,557,695,696,242,261,559,561,560,254,257,565,566,256,248,251,160,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,763,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], [(2,-172554867990400647872580357050106245949505165428511856974028289035802255993585664307052558140329583573175874401239835098141357366411312291052711221235030934808219545894943759373231364432200483564427990280642533139520493848747347506438052783080467571529112192996213936336459911730676833591975572322648970061611593775046699275255772691416318308470219181707409945241265940456050116241538077050552163512096951426191563615743323410858460675298838385284061917912713299108900487256891905052788470660386440130163087348148903153061379025494125561011333428655410091531169317589225443816851506224018757859182932625392933486508524253979189852864537262875132743439413843476159190698066268297161943481350816), (1,-95581015521461711057331522841656378699181864896186040057397187447562826343750649945806701754945678766462638316390193110608824265357793729754058317249492126475781108857587040937544667464715193614931882201698236358060096066038935902515056317193729353177318797549098723324204831517446689506417726339096781570305577202450561987647146102960057811331260641336227971450862070713689140777315559636883444551118073538751620451898495977873584152424569658292101651931802267913267223583592977878847686100536552540175654006919594382332978970049328973606631057767087474456524607984940067321241751518483399980657384692729175116125094448487137557432266977917431724343393641106027144153128406774025618644849936), (0,26660641336884173479167329913338834907455350076033631217514508801320673457772371816166837973784107932050194012570143385168519420083558785911316647480346093271959994335651807990382376362058834161390638532999106300386262622784963031955008121797316875097033855762570507902213788946391666453941104493869882541513260751962826926048617551641046223308448201728123931448261309339213805785490885052819843834216623119941959718049499060632530199187164940574339121135155871633729318735845652790840618794745068604664738249984261062530006120561295746920737986314674436426480760147420161013709082787549010769096713291521118791285361756088016251879184690017415622515582821584574313285790381606134296243050625)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow761, commonRow3, commonRow1126, commonRow4, commonRow368, commonRow967, commonRow8, commonRow538, commonRow539, commonRow1127, commonRow1128, commonRow9, commonRow10, commonRow11, commonRow378, commonRow14, commonRow379, commonRow15, commonRow381, commonRow18, commonRow20, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow389, commonRow29, commonRow390, commonRow31, commonRow32, commonRow33, commonRow34, commonRow1181, commonRow1526, commonRow37, commonRow765, commonRow38, commonRow39, commonRow395, commonRow1599, commonRow398, commonRow634, commonRow45, commonRow635, commonRow545, commonRow546, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1600, commonRow1129, commonRow57, commonRow769, commonRow60, commonRow1130, commonRow62, commonRow549, commonRow63, commonRow64, commonRow66, commonRow67, commonRow70, commonRow1132, commonRow71, commonRow73, commonRow408, commonRow74, commonRow409, commonRow1134, commonRow1601, commonRow413, commonRow77, commonRow639, commonRow416, commonRow80, commonRow834, commonRow640, commonRow418, commonRow554, commonRow774, commonRow83, commonRow85, commonRow422, commonRow86, commonRow556, commonRow423, commonRow89, commonRow425, commonRow426, commonRow91, commonRow93, commonRow96, commonRow97, commonRow98, commonRow776, commonRow99, commonRow100, commonRow101, commonRow102, commonRow428, commonRow103, commonRow104, commonRow105, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow433, commonRow111, commonRow113, commonRow434, commonRow558, commonRow117, commonRow1218, commonRow1527, commonRow1295, commonRow1135, commonRow121, commonRow643, commonRow1219, commonRow1220, commonRow644, commonRow881, commonRow128, commonRow129, commonRow1573, commonRow1296, commonRow443, commonRow132, commonRow446, commonRow134, commonRow1602, commonRow708, commonRow1298, commonRow1138, commonRow647, commonRow838, commonRow782, commonRow451, commonRow150, commonRow712, commonRow155, commonRow783, commonRow162, commonRow1140, commonRow165, commonRow456, commonRow167, commonRow168, commonRow169, commonRow1427, commonRow457, commonRow172, commonRow175, commonRow573, commonRow656, commonRow183, commonRow184, commonRow575, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow1060, commonRow191, commonRow459, commonRow192, commonRow197, commonRow577, commonRow1141, commonRow840, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow790, commonRow580, commonRow1576, commonRow581, commonRow582, commonRow207, commonRow209, commonRow469, commonRow791, commonRow211, commonRow724, commonRow725, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow262, commonRow263, commonRow264, commonRow1603, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow1604, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1578, commonRow1605, commonRow1606, commonRow1607, commonRow1608, commonRow1609, commonRow1610, commonRow1611, commonRow1612, commonRow1613, commonRow1614, commonRow1615, commonRow1616, commonRow1617, commonRow1618, commonRow1619, commonRow1620, commonRow1621, commonRow1622, commonRow1623, commonRow1624, commonRow1625, commonRow1626, commonRow1627, commonRow1628, commonRow1629, commonRow1630, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow1631, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow1595, commonRow534, commonRow1632, commonRow1633, commonRow1634, commonRow1635]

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

end MartonPFR.Certificate.Branch32.R5
