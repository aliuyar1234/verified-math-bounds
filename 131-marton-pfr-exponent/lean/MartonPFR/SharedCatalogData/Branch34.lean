import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch34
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
import MartonPFR.ResolvedData.Common42
import MartonPFR.ResolvedData.Common43
import MartonPFR.ResolvedData.Common45
import MartonPFR.ResolvedData.Common46
import MartonPFR.ResolvedData.Common47
import MartonPFR.ResolvedData.Common48
import MartonPFR.ResolvedData.Common49
import MartonPFR.ResolvedData.Common54
import MartonPFR.ResolvedData.Common62
import MartonPFR.ResolvedData.Common63
import MartonPFR.ResolvedData.Common64
import MartonPFR.ResolvedData.Common65
import MartonPFR.ResolvedData.Common68
import MartonPFR.ResolvedData.Common69
import MartonPFR.ResolvedData.Common70

open Convexity

namespace MartonPFR.Certificate.Branch34.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,119,96,643,7,8,98,142,50,85,105,275,379,3,26,84,295,711,19,5,135,229,30,111,403,60,9,283,284,210,27,28,29,18,182,139,171,645,22,639,446,447,448,449,450,451,131,712,405,457,460,252,462,459,458,274,61,536,533,294,130,20,186,128,368,44,477,66,759,224,155,68,70,156,72,12,73,426,539,541,35,471,120,86,473,88,39,380,381,382,476,478,479,480,101,102,103,4,498,481,699,38,646,502,47,501,91,112,167,69,122,90,45,466,486,487,488,490,557,62,110,532,491,492,493,455,692,108,129,693,694,132,64,133,158,140,141,25,117,138,412,413,143,144,14,165,752,499,46,227,49,145,390,226,500,15,154,157,503,504,124,80,505,427,546,540,452,547,534,196,350,172,166,454,702,173,37,508,474,475,509,510,703,704,514,515,714,104,715,6,729,730,705,706,707,213,181,516,517,178,518,520,553,554,521,392,393,220,221,526,527,529,530,396,531,535,538,542,543,222,544,545,548,550,571,551,537,642,401,402,17,461,464,71,113,230,24,232,408,718,555,415,416,684,239,558,695,696,453,242,261,559,561,254,257,565,566,256,248,251,160,570,578,579,593,594,585,584,588,587,595,596,597,598,574,575,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,245,258,240,422,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-1386974423966750986373398038209840771654682058087118095089537381018900206921209293272242557533624585052366301467656052049385577596783730946299606001141465867836357910038769940748201216232341318934718182431534376725826639059473803745054779755810563011140637630646972364379408847447593672996784406759061534616849120859107506150654918924366156988145421311135873069587017746443211955829977016721062761985257614883430936276864297417385037248674762841681211484512179019085731821258691297236530929642008581711090207435865119541164622962281415817569112066106520369019324218140977031669695332253143715084115577064137289331305572407730611114372752384), (1,-810725430063985769795996105888680092061501800775068363856306671340035162661622329459048486974339228703786719500175927988305787860450786334146688457133575757869945958537905968829039141079913115893289404969595788916531697623638008566364421188666263957675076744157416535150592730067232394068170514665681855116380911263615715127607788081986678340057695441454365421313956041575319375083859386449421520547021472442560284696193968410631595527827356503941570993619395648550620503609676773556594872955404220340140562000034051342767439084384652950959316633875641433212171381817922951475509176927695524552140089129269519655918246322216945621160821760), (0,217876291218296806667242846371076879028946881820637212603927894673158698915189928474423115713110974540858163095535666520647604612030260924600292392482104196384454220304687533587899500793886182265603347683252097214656268225558027992996408767945686385988719997123616887331030472514077272900401430437369615886930431779704703537166787108643327607382955678244066928792750786656517284051103599336594972544121151399449076718029759900574246428855800189547548614364942920914847658279076945935201446378535631117181970308197930428482535100146620252061073282834262407892627770967693500084587767114111049834006538695820074904246684183843709098820263375)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow1125, commonRow2, commonRow3, commonRow1126, commonRow695, commonRow4, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow1179, commonRow9, commonRow10, commonRow11, commonRow696, commonRow378, commonRow14, commonRow15, commonRow381, commonRow1047, commonRow20, commonRow21, commonRow1568, commonRow384, commonRow385, commonRow26, commonRow1048, commonRow27, commonRow28, commonRow29, commonRow390, commonRow31, commonRow763, commonRow33, commonRow34, commonRow35, commonRow1526, commonRow699, commonRow38, commonRow39, commonRow395, commonRow398, commonRow1637, commonRow919, commonRow45, commonRow544, commonRow635, commonRow545, commonRow546, commonRow46, commonRow920, commonRow636, commonRow47, commonRow49, commonRow53, commonRow54, commonRow1182, commonRow58, commonRow769, commonRow60, commonRow62, commonRow549, commonRow63, commonRow64, commonRow66, commonRow67, commonRow68, commonRow70, commonRow71, commonRow638, commonRow73, commonRow408, commonRow74, commonRow409, commonRow413, commonRow77, commonRow639, commonRow416, commonRow80, commonRow703, commonRow834, commonRow640, commonRow553, commonRow418, commonRow554, commonRow555, commonRow83, commonRow422, commonRow86, commonRow423, commonRow89, commonRow93, commonRow557, commonRow96, commonRow97, commonRow99, commonRow100, commonRow103, commonRow104, commonRow429, commonRow107, commonRow108, commonRow432, commonRow109, commonRow642, commonRow433, commonRow111, commonRow112, commonRow113, commonRow115, commonRow434, commonRow117, commonRow560, commonRow1527, commonRow643, commonRow927, commonRow561, commonRow644, commonRow881, commonRow129, commonRow1573, commonRow1296, commonRow1136, commonRow443, commonRow132, commonRow446, commonRow136, commonRow138, commonRow565, commonRow708, commonRow1298, commonRow929, commonRow1184, commonRow648, commonRow838, commonRow782, commonRow451, commonRow150, commonRow712, commonRow155, commonRow156, commonRow159, commonRow570, commonRow716, commonRow456, commonRow718, commonRow167, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow174, commonRow175, commonRow573, commonRow656, commonRow180, commonRow183, commonRow184, commonRow575, commonRow1493, commonRow657, commonRow186, commonRow187, commonRow189, commonRow191, commonRow192, commonRow194, commonRow195, commonRow197, commonRow577, commonRow1141, commonRow840, commonRow465, commonRow203, commonRow205, commonRow206, commonRow467, commonRow659, commonRow580, commonRow1576, commonRow581, commonRow582, commonRow207, commonRow209, commonRow791, commonRow211, commonRow723, commonRow724, commonRow222, commonRow223, commonRow225, commonRow1015, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow1016, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow274, commonRow275, commonRow277, commonRow281, commonRow283, commonRow284, commonRow285, commonRow587, commonRow1642, commonRow1672, commonRow1673, commonRow1644, commonRow1645, commonRow1646, commonRow1674, commonRow1648, commonRow1649, commonRow1650, commonRow1675, commonRow1652, commonRow1676, commonRow1677, commonRow1655, commonRow1656, commonRow1657, commonRow1658, commonRow1678, commonRow1660, commonRow1679, commonRow1680, commonRow1663, commonRow1664, commonRow1681, commonRow1666, commonRow1682, commonRow1668, commonRow317, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow518, commonRow1170, commonRow325, commonRow326, commonRow1089, commonRow1559, commonRow327, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow337, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow819, commonRow526, commonRow527, commonRow1560, commonRow348, commonRow1172, commonRow528, commonRow820, commonRow623, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow532, commonRow533, commonRow534, commonRow1683, commonRow1684, commonRow1685]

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

end MartonPFR.Certificate.Branch34.R5
