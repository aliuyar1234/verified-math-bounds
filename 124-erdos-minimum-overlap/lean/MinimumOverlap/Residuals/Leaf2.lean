import MinimumOverlap.Residuals.Full2.Rows0
import MinimumOverlap.Residuals.Full2.Rows1
import MinimumOverlap.Residuals.Full2.Rows2
import MinimumOverlap.Residuals.Full2.Rows3
import MinimumOverlap.Residuals.Full2.Rows4
import MinimumOverlap.Residuals.Full2.Rows5
import MinimumOverlap.Residuals.Full2.Rows6
import MinimumOverlap.Residuals.Full2.Rows7
import MinimumOverlap.Residuals.Full2.Rows8
import MinimumOverlap.Residuals.Full2.Rows9
import MinimumOverlap.Residuals.Full2.Rows10
import MinimumOverlap.Residuals.Full2.Rows11
import MinimumOverlap.Residuals.Full2.Rows12
import MinimumOverlap.Residuals.Full2.Rows13
import MinimumOverlap.Residuals.Full2.Rows14
import MinimumOverlap.Residuals.Full2.Rows15
import MinimumOverlap.Residuals.Full2.Rows16
import MinimumOverlap.Residuals.Full2.Rows17
import MinimumOverlap.Residuals.Full2.Rows18
import MinimumOverlap.Residuals.Full2.Rows19
import MinimumOverlap.Residuals.Full2.Rows20
import MinimumOverlap.Residuals.Full2.Rows21
import MinimumOverlap.Residuals.Full2.Rows22
import MinimumOverlap.Residuals.Full2.Rows23
import MinimumOverlap.Residuals.Full2.Rows24
import MinimumOverlap.Residuals.Full2.Rows25
import MinimumOverlap.Residuals.Full2.Rows26
import MinimumOverlap.Residuals.Full2.Rows27
import MinimumOverlap.Residuals.Full2.Rows28
import MinimumOverlap.Residuals.Full2.Rows29
import MinimumOverlap.Residuals.Full2.Rows30
import MinimumOverlap.Residuals.Full2.Rows31
import MinimumOverlap.Residuals.Full2.Rows32
import MinimumOverlap.Residuals.Full2.Rows33
import MinimumOverlap.Residuals.Full2.Rows34
import MinimumOverlap.Residuals.Full2.Rows35
import MinimumOverlap.Residuals.Full2.Rows36
import MinimumOverlap.Residuals.Full2.Rows37
import MinimumOverlap.Residuals.Full2.Rows38
import MinimumOverlap.Residuals.Full2.Rows39
import MinimumOverlap.Residuals.Full2.Rows40
import MinimumOverlap.Residuals.Full2.Rows41
import MinimumOverlap.Residuals.Full2.Rows42
import MinimumOverlap.Residuals.Full2.Rows43
import MinimumOverlap.Residuals.Full2.Rows44
import MinimumOverlap.Residuals.Full2.Rows45
import MinimumOverlap.Residuals.Full2.Rows46
import MinimumOverlap.Residuals.Full2.Rows47
import MinimumOverlap.Residuals.Full2.Rows48
import MinimumOverlap.Residuals.Full2.Rows49
import MinimumOverlap.Residuals.Full2.Rows50
import MinimumOverlap.Residuals.Full2.Rows51
import MinimumOverlap.Residuals.Full2.Rows52
import MinimumOverlap.Residuals.Full2.Rows53
import MinimumOverlap.Residuals.Full2.Rows54
import MinimumOverlap.Residuals.Full2.Rows55
import MinimumOverlap.Residuals.Full2.Rows56
import MinimumOverlap.Residuals.Full2.Rows57
import MinimumOverlap.Residuals.Full2.Rows58
import MinimumOverlap.Residuals.Full2.Rows59
import MinimumOverlap.Residuals.Full2.Rows60
import MinimumOverlap.Residuals.Full2.Rows61
import MinimumOverlap.Residuals.Full2.Rows62
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source2
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem completeRows : consecutive (fun i => packedRowOK i=true) 503 0 :=
  ⟨full0, full1, full2, full3, full4, full5, full6, full7, full8, full9, full10, full11, full12, full13, full14, full15, full16, full17, full18, full19, full20, full21, full22, full23, full24, full25, full26, full27, full28, full29, full30, full31, full32, full33, full34, full35, full36, full37, full38, full39, full40, full41, full42, full43, full44, full45, full46, full47, full48, full49, full50, full51, full52, full53, full54, full55, full56, full57, full58, full59, full60, full61, full62, full63, full64, full65, full66, full67, full68, full69, full70, full71, full72, full73, full74, full75, full76, full77, full78, full79, full80, full81, full82, full83, full84, full85, full86, full87, full88, full89, full90, full91, full92, full93, full94, full95, full96, full97, full98, full99, full100, full101, full102, full103, full104, full105, full106, full107, full108, full109, full110, full111, full112, full113, full114, full115, full116, full117, full118, full119, full120, full121, full122, full123, full124, full125, full126, full127, full128, full129, full130, full131, full132, full133, full134, full135, full136, full137, full138, full139, full140, full141, full142, full143, full144, full145, full146, full147, full148, full149, full150, full151, full152, full153, full154, full155, full156, full157, full158, full159, full160, full161, full162, full163, full164, full165, full166, full167, full168, full169, full170, full171, full172, full173, full174, full175, full176, full177, full178, full179, full180, full181, full182, full183, full184, full185, full186, full187, full188, full189, full190, full191, full192, full193, full194, full195, full196, full197, full198, full199, full200, full201, full202, full203, full204, full205, full206, full207, full208, full209, full210, full211, full212, full213, full214, full215, full216, full217, full218, full219, full220, full221, full222, full223, full224, full225, full226, full227, full228, full229, full230, full231, full232, full233, full234, full235, full236, full237, full238, full239, full240, full241, full242, full243, full244, full245, full246, full247, full248, full249, full250, full251, full252, full253, full254, full255, full256, full257, full258, full259, full260, full261, full262, full263, full264, full265, full266, full267, full268, full269, full270, full271, full272, full273, full274, full275, full276, full277, full278, full279, full280, full281, full282, full283, full284, full285, full286, full287, full288, full289, full290, full291, full292, full293, full294, full295, full296, full297, full298, full299, full300, full301, full302, full303, full304, full305, full306, full307, full308, full309, full310, full311, full312, full313, full314, full315, full316, full317, full318, full319, full320, full321, full322, full323, full324, full325, full326, full327, full328, full329, full330, full331, full332, full333, full334, full335, full336, full337, full338, full339, full340, full341, full342, full343, full344, full345, full346, full347, full348, full349, full350, full351, full352, full353, full354, full355, full356, full357, full358, full359, full360, full361, full362, full363, full364, full365, full366, full367, full368, full369, full370, full371, full372, full373, full374, full375, full376, full377, full378, full379, full380, full381, full382, full383, full384, full385, full386, full387, full388, full389, full390, full391, full392, full393, full394, full395, full396, full397, full398, full399, full400, full401, full402, full403, full404, full405, full406, full407, full408, full409, full410, full411, full412, full413, full414, full415, full416, full417, full418, full419, full420, full421, full422, full423, full424, full425, full426, full427, full428, full429, full430, full431, full432, full433, full434, full435, full436, full437, full438, full439, full440, full441, full442, full443, full444, full445, full446, full447, full448, full449, full450, full451, full452, full453, full454, full455, full456, full457, full458, full459, full460, full461, full462, full463, full464, full465, full466, full467, full468, full469, full470, full471, full472, full473, full474, full475, full476, full477, full478, full479, full480, full481, full482, full483, full484, full485, full486, full487, full488, full489, full490, full491, full492, full493, full494, full495, full496, full497, full498, full499, full500, full501, full502, trivial⟩

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  large_residual model sourceTree rfl sourceTree_valid cached cached_ok Leaf2.cfg rfl Leaf2.rowAt matrixWeight
    Leaf2.positive_semidefinite (by decide +kernel) completeRows x

theorem outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := outer_model_bound model lo hi ((380635951724713:ℚ)/10^15)
    (by decide +kernel) physical_residual hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source2
