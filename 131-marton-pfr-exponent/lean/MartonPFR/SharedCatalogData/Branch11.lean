import MartonPFR.ResolvedCheck
import MartonPFR.Rows.Branch11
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
import MartonPFR.ResolvedData.Common12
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
import MartonPFR.ResolvedData.Common37
import MartonPFR.ResolvedData.Common38

open Convexity

namespace MartonPFR.Certificate.Branch11.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common

def inner : MatrixReplay := ⟨#[2,1,0,17,12,18,142,50,85,19,5,135,229,30,111,105,275,403,60,9,283,284,210,26,27,28,8,29,22,44,440,526,700,645,639,119,96,98,446,447,448,449,450,451,452,453,426,454,294,145,455,456,405,457,458,459,460,252,20,701,518,561,557,536,538,461,463,464,465,130,295,102,477,499,186,128,368,224,3,692,46,108,151,178,691,155,68,70,156,72,73,239,35,720,471,120,86,473,88,39,380,381,382,476,478,479,480,62,4,535,462,101,66,103,274,61,533,498,534,542,110,490,14,15,84,16,113,57,55,114,59,116,719,537,545,69,122,466,486,488,427,540,481,90,37,47,647,648,81,80,93,126,127,45,491,492,493,693,694,132,406,139,140,141,497,223,25,117,138,412,413,143,144,129,246,247,650,651,390,226,500,154,91,157,38,501,502,503,504,124,655,656,657,658,659,505,546,547,541,196,350,171,172,166,173,474,227,475,241,713,408,731,732,208,728,192,514,515,729,730,213,181,516,517,389,391,392,393,733,734,82,723,724,725,401,402,220,221,527,529,530,396,531,532,539,543,222,487,544,674,548,167,550,675,681,7,551,230,100,407,553,554,555,682,556,24,153,232,708,104,709,520,147,683,415,416,684,558,441,695,696,240,242,261,559,11,245,562,257,685,565,686,566,248,699,149,258,687,160,568,583,584,585,589,590,591,592,571,570,578,579,445,593,594,588,587,595,596,597,598,574,575,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,582,581,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,423,136,255,254,251,422,688,256,260,42,200,33,40,32], #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [(2,-4317933624978302301990604378752738278013229992943986867961112897038544818835381439326534323031138338702399731358738585367734139437010728743977972419617042599162963368441707553451481133887530717814641151654702152140367822250482991464671763684571883325936726484094435807874889395611989065680968696086646807488059141688708140423919262340918485096065686006313633579243281949277196394211608468294662344420498599515321314067385656553505442012417571793903822871624110527872835464837840019513224526736737138811218250748372693540842745194702340451967274096089356257299947137272766693152646704730045924090218918022008173121624949613280923579339813604134795948502412693262832233687512498332924725542960789783433910716697492733011580818892807140666821445875662558608), (1,-437417644222070049695023209002135466816560769842580373692131262524909687968028344381717782330336923120203925608751843473823068701029118135794552085980144988266972827816101455910159775439806088087271411600052659334410377203065251142779808361848222319121776937114808341763725022989686437166152184170076579861897319324190565237905225666713272544046168368907635410145575253239152117825456506734134743904703315911632590227259813768468186589295701154522477529255145447970261010320849958539780064510947381988842766158513142002292312276624988549551798805320255445090618893948989241847077868659698635576663874475209367681341536890224141144934928614382991389912960689197688173560205158465124224423502723902161748708068465901982931693378040868401769442068740850440), (0,285526897235332016673278285839430007415934950680165502232352056795728853732821209057158247157563342890916317558901651078660382429174906661306734488246956839759839844408980205325247928037913592259625331272465703557853629624531334011781754562600331514396214462368159269993894844801622185483346817786558865893897763257611930020697678382751056098178616063862812098020745086360880204151256781463213574834207612442151605250026486968334299548805714401625198854753019452976344265974917016431581416198322733838092485100771749831619741582957203643234168131438684459700776916116484210638691655145123448924936755536917997887554795429219468822322356606488298670071412456597358215046472420225435303647820910927098115099501630521284548456776735078406930300421066198125)]⟩

def signedData : Array (ProvenRow commonContext) := #[.zero _, commonRow365, commonRow3, commonRow368, commonRow6, commonRow370, commonRow8, commonRow538, commonRow539, commonRow372, commonRow629, commonRow9, commonRow376, commonRow10, commonRow11, commonRow377, commonRow12, commonRow13, commonRow378, commonRow379, commonRow15, commonRow16, commonRow631, commonRow827, commonRow19, commonRow20, commonRow632, commonRow21, commonRow384, commonRow828, commonRow541, commonRow385, commonRow26, commonRow829, commonRow28, commonRow29, commonRow390, commonRow30, commonRow31, commonRow763, commonRow874, commonRow830, commonRow36, commonRow37, commonRow543, commonRow764, commonRow765, commonRow38, commonRow39, commonRow40, commonRow831, commonRow41, commonRow44, commonRow45, commonRow545, commonRow875, commonRow546, commonRow47, commonRow48, commonRow49, commonRow53, commonRow54, commonRow832, commonRow56, commonRow60, commonRow62, commonRow549, commonRow404, commonRow63, commonRow64, commonRow65, commonRow66, commonRow67, commonRow68, commonRow69, commonRow70, commonRow771, commonRow71, commonRow73, commonRow74, commonRow700, commonRow702, commonRow76, commonRow551, commonRow413, commonRow77, commonRow876, commonRow416, commonRow833, commonRow80, commonRow834, commonRow82, commonRow553, commonRow418, commonRow83, commonRow877, commonRow878, commonRow556, commonRow89, commonRow879, commonRow90, commonRow641, commonRow775, commonRow91, commonRow93, commonRow557, commonRow96, commonRow97, commonRow99, commonRow100, commonRow101, commonRow102, commonRow104, commonRow105, commonRow106, commonRow107, commonRow108, commonRow109, commonRow642, commonRow433, commonRow110, commonRow111, commonRow113, commonRow114, commonRow115, commonRow434, commonRow558, commonRow117, commonRow119, commonRow778, commonRow121, commonRow880, commonRow123, commonRow881, commonRow440, commonRow128, commonRow882, commonRow443, commonRow444, commonRow131, commonRow135, commonRow646, commonRow837, commonRow143, commonRow144, commonRow883, commonRow147, commonRow780, commonRow781, commonRow838, commonRow148, commonRow150, commonRow152, commonRow154, commonRow155, commonRow651, commonRow785, commonRow884, commonRow652, commonRow839, commonRow653, commonRow164, commonRow166, commonRow456, commonRow168, commonRow169, commonRow171, commonRow457, commonRow172, commonRow173, commonRow174, commonRow175, commonRow176, commonRow573, commonRow177, commonRow183, commonRow720, commonRow458, commonRow657, commonRow186, commonRow576, commonRow187, commonRow188, commonRow190, commonRow191, commonRow192, commonRow194, commonRow196, commonRow462, commonRow197, commonRow198, commonRow577, commonRow463, commonRow721, commonRow464, commonRow203, commonRow204, commonRow205, commonRow206, commonRow659, commonRow580, commonRow722, commonRow583, commonRow208, commonRow209, commonRow210, commonRow212, commonRow213, commonRow214, commonRow215, commonRow724, commonRow217, commonRow218, commonRow725, commonRow219, commonRow220, commonRow221, commonRow222, commonRow223, commonRow224, commonRow225, commonRow226, commonRow227, commonRow228, commonRow229, commonRow230, commonRow231, commonRow232, commonRow233, commonRow234, commonRow235, commonRow236, commonRow237, commonRow238, commonRow239, commonRow240, commonRow241, commonRow242, commonRow243, commonRow244, commonRow245, commonRow246, commonRow247, commonRow248, commonRow249, commonRow250, commonRow841, commonRow254, commonRow256, commonRow257, commonRow258, commonRow259, commonRow482, commonRow585, commonRow260, commonRow261, commonRow483, commonRow262, commonRow263, commonRow264, commonRow266, commonRow267, commonRow268, commonRow269, commonRow270, commonRow484, commonRow271, commonRow662, commonRow273, commonRow274, commonRow275, commonRow277, commonRow279, commonRow280, commonRow281, commonRow282, commonRow283, commonRow284, commonRow285, commonRow287, commonRow288, commonRow587, commonRow885, commonRow886, commonRow887, commonRow888, commonRow889, commonRow890, commonRow891, commonRow892, commonRow893, commonRow894, commonRow895, commonRow896, commonRow897, commonRow898, commonRow899, commonRow900, commonRow901, commonRow902, commonRow903, commonRow904, commonRow905, commonRow906, commonRow907, commonRow908, commonRow510, commonRow909, commonRow910, commonRow911, commonRow912, commonRow316, commonRow317, commonRow318, commonRow320, commonRow516, commonRow517, commonRow322, commonRow323, commonRow324, commonRow616, commonRow325, commonRow326, commonRow617, commonRow327, commonRow618, commonRow328, commonRow329, commonRow520, commonRow330, commonRow331, commonRow690, commonRow332, commonRow333, commonRow619, commonRow334, commonRow523, commonRow336, commonRow524, commonRow338, commonRow340, commonRow341, commonRow342, commonRow913, commonRow620, commonRow344, commonRow527, commonRow621, commonRow347, commonRow348, commonRow622, commonRow528, commonRow350, commonRow529, commonRow352, commonRow353, commonRow354, commonRow530, commonRow531, commonRow356, commonRow532, commonRow754, commonRow914, commonRow915, commonRow916, commonRow917]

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

end MartonPFR.Certificate.Branch11.R5
