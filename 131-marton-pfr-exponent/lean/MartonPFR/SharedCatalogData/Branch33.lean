import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch33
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
import MartonPFR.ResolvedData.Common31
import MartonPFR.ResolvedData.Common32
import MartonPFR.ResolvedData.Common34
import MartonPFR.ResolvedData.Common36
import MartonPFR.ResolvedData.Common38
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common50
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common60
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common66
import MartonPFR.ResolvedData.Common68
import MartonPFR.ResolvedData.Common69

open Convexity

namespace MartonPFR.Certificate.Branch33.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,98,119,643,7,8,142,50,85,96,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,27,28,29,18,182,139,171,526,44,700,645,22,639,446,447,448,452,453,426,405,457,451,449,458,459,460,252,450,454,239,3,462,701,518,274,61,536,533,20,186,128,368,477,66,759,224,155,68,70,156,72,12,73,539,541,35,471,120,86,473,88,39,294,380,381,382,476,478,479,480,101,102,103,100,4,498,481,699,38,646,502,37,508,91,112,69,122,490,557,62,110,532,45,491,492,493,455,692,47,90,222,160,108,129,693,466,694,132,158,140,141,25,117,138,412,413,143,144,406,84,14,165,752,487,499,46,227,49,145,390,226,500,15,154,157,130,503,486,504,124,80,505,427,546,540,547,534,223,196,350,172,166,167,173,501,474,475,509,510,407,514,515,213,181,516,517,6,178,553,554,389,391,665,666,667,521,392,393,394,395,396,401,402,220,221,527,529,530,295,531,535,537,488,538,542,543,544,545,548,550,571,408,230,17,147,551,71,113,24,232,708,104,709,520,246,650,555,415,416,684,558,695,696,242,261,559,561,254,257,565,566,256,248,461,251,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,2,2,2,1,2,2,1,2,2,2,2,1,2,2,1,2,2,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1], [(2,-22124046353856324819001543372205621309239206102127457150182667015962185686961095348061823375534174421538568298502445040237759319062274650956398471429917544670854218406487461132561160297576525360173002603273594050762364615027553815418837814495391471992937383918289214050781912013129131156658068273340787714118072720740757778755906707229328423173266420599683106579081576052821073238766446145091671745534714842276063136580320597430789853054984000645900781835080242286398385043626007145825581959381499317915670666820437270515150279650166004330044463669558873346463091300301991239735580133710887617828917094293285092778204087468862359761832679974383564368880784), (1,-12507158161499848033704872420242660555399817565024664017903560350534865744642530700198563527228729735675353709498233020915984225917287828022559382660590885456628643412625043972019351390746792014998369131202309931691109458516152068154880097317352273219869704746917836645721406298387762719501851580584277764576277414716520936135473289942593812149684163033754470510048433674945714240748062316381267603731274448163318146624468795502191823133034578471232166374500463865382220037298202934509033428206284975551090152326328590959838541935695625610192349950619551344061450736994784635765371336582418369593032667154400054355525665964454810597085012560333320088003772), (0,3441335399239500586522555641453398688289816631751584941260721990875258741129379061667985512871229972614879518150145618182724226445207804252249311969132851303452414274447628660732575780935048271961627347083960679847437630876289931804258688635613883631265974816751167463512384927567949688059858729508061721214659051186847669419692517645167441107653268575986097359881201484624381385979156191552129511775535869324342732964643813255860713609041418470948246427234716497527129855689690232763601696274403152547150351588416144736187405023012098466084246209645773171128686762142252833236303065984862528963407862304712588431560916764901850183551870465872784243927125)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow2, commonRow3, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow629, commonRow9, commonRow10, commonRow377, commonRow378, commonRow14, commonRow379, commonRow15, commonRow540, commonRow630, commonRow1636, commonRow381, commonRow631, commonRow1047, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow32, commonRow763, commonRow33, commonRow34, commonRow1181, commonRow1526, commonRow38, commonRow39, commonRow398, commonRow1637, commonRow919, commonRow45, commonRow544, commonRow1454, commonRow635, commonRow545, commonRow546, commonRow920, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1600, commonRow1182, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow1638, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow770, commonRow70, commonRow71, commonRow1133, commonRow73, commonRow408, commonRow74, commonRow409, commonRow701, commonRow413, commonRow77, commonRow416, commonRow80, commonRow553, commonRow418, commonRow554, commonRow555, commonRow83, commonRow86, commonRow877, commonRow87, commonRow556, commonRow423, commonRow89, commonRow90, commonRow424, commonRow1639, commonRow91, commonRow93, commonRow557, commonRow96, commonRow97, commonRow926, commonRow99, commonRow100, commonRow103, commonRow104, commonRow105, commonRow106, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow112, commonRow113, commonRow115, commonRow434, commonRow117, commonRow435, commonRow560, commonRow1527, commonRow124, commonRow1220, commonRow881, commonRow128, commonRow129, commonRow1573, commonRow1296, commonRow443, commonRow132, commonRow135, commonRow1640, commonRow137, commonRow708, commonRow1298, commonRow929, commonRow1184, commonRow451, commonRow150, commonRow712, commonRow155, commonRow713, commonRow651, commonRow1641, commonRow653, commonRow654, commonRow456, commonRow167, commonRow168, commonRow169, commonRow457, commonRow172, commonRow174, commonRow175, commonRow573, commonRow183, commonRow184, commonRow458, commonRow657, commonRow186, commonRow187, commonRow188, commonRow189, commonRow192, commonRow194, commonRow658, commonRow195, commonRow462, commonRow197, commonRow577, commonRow1141, commonRow464, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow581, commonRow582, commonRow207, commonRow209, commonRow211, commonRow220, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1642, commonRow1643, commonRow1644, commonRow1645, commonRow1646, commonRow1647, commonRow1648, commonRow1649, commonRow1650, commonRow1651, commonRow1652, commonRow1653, commonRow1654, commonRow1655, commonRow1656, commonRow1657, commonRow1658, commonRow1659, commonRow1660, commonRow1661, commonRow1662, commonRow1663, commonRow1664, commonRow1665, commonRow1666, commonRow1667, commonRow1668, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1669, commonRow1633, commonRow1670, commonRow1671]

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

end MartonPFR.Certificate.Branch33.R5
