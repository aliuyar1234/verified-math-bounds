import MinimumOverlap.Residuals.Full1.Rows0
import MinimumOverlap.Residuals.Full1.Rows1
import MinimumOverlap.Residuals.Full1.Rows2
import MinimumOverlap.Residuals.Full1.Rows3
import MinimumOverlap.Residuals.Full1.Rows4
import MinimumOverlap.Residuals.Full1.Rows5
import MinimumOverlap.Residuals.Full1.Rows6
import MinimumOverlap.Residuals.Full1.Rows7
import MinimumOverlap.Residuals.Full1.Rows8
import MinimumOverlap.Residuals.Full1.Rows9
import MinimumOverlap.Residuals.Full1.Rows10
import MinimumOverlap.Residuals.Full1.Rows11
import MinimumOverlap.Residuals.Full1.Rows12
import MinimumOverlap.Residuals.Full1.Rows13
import MinimumOverlap.Residuals.Full1.Rows14
import MinimumOverlap.Residuals.Full1.Rows15
import MinimumOverlap.Residuals.Full1.Rows16
import MinimumOverlap.Residuals.Full1.Rows17
import MinimumOverlap.Residuals.Full1.Rows18
import MinimumOverlap.Residuals.Full1.Rows19
import MinimumOverlap.Residuals.Full1.Rows20
import MinimumOverlap.Residuals.Full1.Rows21
import MinimumOverlap.Residuals.Full1.Rows22
import MinimumOverlap.Residuals.Full1.Rows23
import MinimumOverlap.Residuals.Full1.Rows24
import MinimumOverlap.Residuals.Full1.Rows25
import MinimumOverlap.Residuals.Full1.Rows26
import MinimumOverlap.Residuals.Full1.Rows27
import MinimumOverlap.Residuals.Full1.Rows28
import MinimumOverlap.Residuals.Full1.Rows29
import MinimumOverlap.Residuals.Full1.Rows30
import MinimumOverlap.Residuals.Full1.Rows31
import MinimumOverlap.Residuals.Full1.Rows32
import MinimumOverlap.Residuals.Full1.Rows33
import MinimumOverlap.Residuals.Full1.Rows34
import MinimumOverlap.Residuals.Full1.Rows35
import MinimumOverlap.Residuals.Full1.Rows36
import MinimumOverlap.Residuals.Full1.Rows37
import MinimumOverlap.Residuals.Full1.Rows38
import MinimumOverlap.Residuals.Full1.Rows39
import MinimumOverlap.Residuals.Full1.Rows40
import MinimumOverlap.Residuals.Full1.Rows41
import MinimumOverlap.Residuals.Full1.Rows42
import MinimumOverlap.Residuals.Full1.Rows43
import MinimumOverlap.Residuals.Full1.Rows44
import MinimumOverlap.Residuals.Full1.Rows45
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem completeRows : consecutive (fun i => packedRowOK i=true) 363 0 :=
  ⟨full0, full1, full2, full3, full4, full5, full6, full7, full8, full9, full10, full11, full12, full13, full14, full15, full16, full17, full18, full19, full20, full21, full22, full23, full24, full25, full26, full27, full28, full29, full30, full31, full32, full33, full34, full35, full36, full37, full38, full39, full40, full41, full42, full43, full44, full45, full46, full47, full48, full49, full50, full51, full52, full53, full54, full55, full56, full57, full58, full59, full60, full61, full62, full63, full64, full65, full66, full67, full68, full69, full70, full71, full72, full73, full74, full75, full76, full77, full78, full79, full80, full81, full82, full83, full84, full85, full86, full87, full88, full89, full90, full91, full92, full93, full94, full95, full96, full97, full98, full99, full100, full101, full102, full103, full104, full105, full106, full107, full108, full109, full110, full111, full112, full113, full114, full115, full116, full117, full118, full119, full120, full121, full122, full123, full124, full125, full126, full127, full128, full129, full130, full131, full132, full133, full134, full135, full136, full137, full138, full139, full140, full141, full142, full143, full144, full145, full146, full147, full148, full149, full150, full151, full152, full153, full154, full155, full156, full157, full158, full159, full160, full161, full162, full163, full164, full165, full166, full167, full168, full169, full170, full171, full172, full173, full174, full175, full176, full177, full178, full179, full180, full181, full182, full183, full184, full185, full186, full187, full188, full189, full190, full191, full192, full193, full194, full195, full196, full197, full198, full199, full200, full201, full202, full203, full204, full205, full206, full207, full208, full209, full210, full211, full212, full213, full214, full215, full216, full217, full218, full219, full220, full221, full222, full223, full224, full225, full226, full227, full228, full229, full230, full231, full232, full233, full234, full235, full236, full237, full238, full239, full240, full241, full242, full243, full244, full245, full246, full247, full248, full249, full250, full251, full252, full253, full254, full255, full256, full257, full258, full259, full260, full261, full262, full263, full264, full265, full266, full267, full268, full269, full270, full271, full272, full273, full274, full275, full276, full277, full278, full279, full280, full281, full282, full283, full284, full285, full286, full287, full288, full289, full290, full291, full292, full293, full294, full295, full296, full297, full298, full299, full300, full301, full302, full303, full304, full305, full306, full307, full308, full309, full310, full311, full312, full313, full314, full315, full316, full317, full318, full319, full320, full321, full322, full323, full324, full325, full326, full327, full328, full329, full330, full331, full332, full333, full334, full335, full336, full337, full338, full339, full340, full341, full342, full343, full344, full345, full346, full347, full348, full349, full350, full351, full352, full353, full354, full355, full356, full357, full358, full359, full360, full361, full362, trivial⟩

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  large_residual model sourceTree rfl sourceTree_valid cached cached_ok Leaf1.cfg rfl Leaf1.rowAt matrixWeight
    Leaf1.positive_semidefinite (by decide +kernel) completeRows x

end MinimumOverlap.Certificate.Source1
