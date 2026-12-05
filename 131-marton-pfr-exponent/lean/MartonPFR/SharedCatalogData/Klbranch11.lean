import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Klbranch11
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
import MartonPFR.ResolvedData.Special31
import MartonPFR.ResolvedData.Special32
import MartonPFR.ResolvedData.Special33
import MartonPFR.ResolvedData.Special34
import MartonPFR.ResolvedData.Special35
import MartonPFR.ResolvedData.Special37
import MartonPFR.ResolvedData.Special38
import MartonPFR.ResolvedData.Special39

open Convexity

namespace MartonPFR.Certificate.Klbranch11.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,26,520,7,8,102,104,44,528,527,526,84,14,165,66,3,17,12,18,22,19,190,142,50,85,643,119,96,5,135,71,68,69,229,30,111,62,4,64,60,105,275,403,24,15,25,9,283,284,210,29,27,440,645,639,443,444,445,452,453,426,405,457,451,449,447,458,459,460,448,252,461,463,464,465,130,223,455,160,692,655,11,675,114,753,683,20,186,128,368,224,46,108,151,178,691,155,70,156,72,73,35,471,120,86,473,88,39,294,380,381,382,476,477,478,479,480,535,462,101,103,98,100,534,542,110,16,113,57,55,59,116,122,90,45,466,486,487,488,123,124,139,171,182,786,274,489,406,61,427,540,481,490,81,80,93,126,127,491,492,493,693,694,133,656,754,497,806,546,498,140,141,117,138,450,547,548,412,413,143,144,787,129,145,390,226,500,653,654,154,557,558,561,544,538,503,504,657,658,659,474,674,505,533,541,196,350,166,167,172,173,47,475,49,227,509,510,514,515,193,194,195,518,389,391,521,392,393,91,82,401,402,220,221,28,529,530,295,499,396,531,532,536,537,539,543,222,545,550,523,525,38,556,551,552,230,553,554,555,446,153,232,408,208,415,416,684,441,695,696,559,697,685,240,698,37,242,261,245,562,257,565,686,566,248,699,149,687,568,569,570,571,572,573,574,575,782,632,631,583,584,585,586,587,588,798,246,578,579,593,594,595,596,597,598,599,600,591,592,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,633,634,635,636,637,638,423,136,255,254,251,258,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1], [(2,-3465266579978339055375026827144401287139155484891911369599135409802522467465796339043390437650073521826540876701728757333743892441474599915823920250223429746169186177751138328900105464647605156769195509323705952160547809283050870998869010811216884397444909079582567790025547626759401527793106837107885100594380733528439037189048428877409201644244022275997099929540101129968240327269029656427038832338385251145955263851153403347974764800498499600952083549813741593670633580877057297131983911735477516846539287535265483015456032924207588631309262154994290736189505283140383590646480119627252968553728433010771322071952175693195810933330725464001310595903492633892100133361772), (1,-351040351107148453336663737267078166198616779650742216078093817677917511182428827380441327880821580666498709431978013798401545199805041752834801855013571474088511983530033037883112501729484489701923058447472608759421043124057828386800657971676763777066268016581252229255997166596243829662235216118705355054074650402910381720328103073364210148719619249601200047181697676592493561949933114154940944591624860036633208349873983624176803698709504892432854049818962409191663636265816318551445931041604867776616621320724342113745181107595368928603988991113634580447164186745059444396311415417826879329301515107350250488622542314354610262029160562208396382325908567679262808204594), (0,229834714728081351612989260310969146808318226235723027521379962296210242372030911261396070119388271205291847419746473651352577812960436720405657088550630690715184668780376787162069349265609902717063738609513583721952174062366361146837634094675912795748654168132038636332776369011031583571989790561218369737516700805939664494183314424819449274073343136075043275538669798985852805998086096394819135568758160287421563811623113726041835711647038363352454526853503806788840078516827136277211511201181098795968914277792474355725839523435115263685450846746647293113884426797851893335598969707521588088809819665923210366409804691938276817654096372812642010523479009559924462028125)]⟩

def signedData : Array (ProvenRow specialContext) := #[.zero _, specialRow1, specialRow835, specialRow765, specialRow351, specialRow633, specialRow3, specialRow527, specialRow4, specialRow5, specialRow528, specialRow888, specialRow6, specialRow766, specialRow7, specialRow355, specialRow356, specialRow357, specialRow11, specialRow12, specialRow14, specialRow16, specialRow17, specialRow18, specialRow19, specialRow23, specialRow362, specialRow889, specialRow767, specialRow638, specialRow27, specialRow364, specialRow29, specialRow30, specialRow31, specialRow32, specialRow35, specialRow531, specialRow890, specialRow367, specialRow891, specialRow892, specialRow893, specialRow44, specialRow640, specialRow46, specialRow47, specialRow48, specialRow49, specialRow369, specialRow50, specialRow841, specialRow51, specialRow371, specialRow52, specialRow535, specialRow54, specialRow770, specialRow771, specialRow537, specialRow894, specialRow844, specialRow56, specialRow373, specialRow895, specialRow59, specialRow60, specialRow375, specialRow896, specialRow63, specialRow65, specialRow378, specialRow67, specialRow379, specialRow68, specialRow381, specialRow382, specialRow69, specialRow383, specialRow846, specialRow847, specialRow897, specialRow72, specialRow73, specialRow898, specialRow74, specialRow899, specialRow386, specialRow544, specialRow387, specialRow644, specialRow76, specialRow77, specialRow547, specialRow81, specialRow82, specialRow389, specialRow390, specialRow548, specialRow774, specialRow392, specialRow89, specialRow90, specialRow91, specialRow394, specialRow549, specialRow94, specialRow95, specialRow646, specialRow96, specialRow97, specialRow552, specialRow776, specialRow98, specialRow99, specialRow100, specialRow103, specialRow104, specialRow105, specialRow107, specialRow647, specialRow111, specialRow398, specialRow112, specialRow113, specialRow114, specialRow115, specialRow117, specialRow118, specialRow120, specialRow401, specialRow123, specialRow778, specialRow900, specialRow780, specialRow403, specialRow404, specialRow131, specialRow650, specialRow406, specialRow408, specialRow410, specialRow133, specialRow901, specialRow412, specialRow414, specialRow142, specialRow143, specialRow902, specialRow145, specialRow567, specialRow152, specialRow420, specialRow154, specialRow423, specialRow156, specialRow157, specialRow791, specialRow903, specialRow427, specialRow429, specialRow574, specialRow163, specialRow164, specialRow165, specialRow436, specialRow437, specialRow438, specialRow904, specialRow577, specialRow662, specialRow578, specialRow167, specialRow442, specialRow905, specialRow446, specialRow794, specialRow170, specialRow665, specialRow447, specialRow172, specialRow448, specialRow853, specialRow173, specialRow906, specialRow666, specialRow580, specialRow451, specialRow175, specialRow180, specialRow181, specialRow581, specialRow453, specialRow184, specialRow907, specialRow189, specialRow455, specialRow456, specialRow192, specialRow668, specialRow582, specialRow583, specialRow195, specialRow462, specialRow463, specialRow584, specialRow197, specialRow465, specialRow466, specialRow199, specialRow203, specialRow204, specialRow207, specialRow208, specialRow209, specialRow211, specialRow586, specialRow212, specialRow215, specialRow216, specialRow217, specialRow587, specialRow799, specialRow468, specialRow220, specialRow221, specialRow222, specialRow223, specialRow469, specialRow224, specialRow225, specialRow226, specialRow227, specialRow228, specialRow229, specialRow230, specialRow231, specialRow232, specialRow470, specialRow233, specialRow234, specialRow235, specialRow236, specialRow237, specialRow238, specialRow239, specialRow240, specialRow241, specialRow243, specialRow245, specialRow246, specialRow247, specialRow248, specialRow249, specialRow590, specialRow250, specialRow251, specialRow252, specialRow253, specialRow254, specialRow255, specialRow473, specialRow256, specialRow257, specialRow258, specialRow259, specialRow260, specialRow261, specialRow669, specialRow263, specialRow265, specialRow266, specialRow268, specialRow476, specialRow269, specialRow477, specialRow271, specialRow478, specialRow272, specialRow800, specialRow801, specialRow593, specialRow908, specialRow909, specialRow910, specialRow911, specialRow912, specialRow913, specialRow914, specialRow915, specialRow916, specialRow917, specialRow918, specialRow919, specialRow920, specialRow921, specialRow922, specialRow923, specialRow924, specialRow925, specialRow926, specialRow927, specialRow928, specialRow929, specialRow930, specialRow931, specialRow298, specialRow932, specialRow933, specialRow934, specialRow935, specialRow505, specialRow304, specialRow305, specialRow307, specialRow308, specialRow309, specialRow310, specialRow311, specialRow936, specialRow313, specialRow507, specialRow314, specialRow508, specialRow315, specialRow622, specialRow316, specialRow317, specialRow318, specialRow319, specialRow700, specialRow320, specialRow321, specialRow623, specialRow323, specialRow324, specialRow325, specialRow326, specialRow510, specialRow328, specialRow329, specialRow330, specialRow701, specialRow331, specialRow937, specialRow515, specialRow333, specialRow702, specialRow334, specialRow335, specialRow337, specialRow338, specialRow339, specialRow340, specialRow341, specialRow342, specialRow343, specialRow520, specialRow344, specialRow625, specialRow938, specialRow939, specialRow940, specialRow941]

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

end MartonPFR.Certificate.Klbranch11.R5
