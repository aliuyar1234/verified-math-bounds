import MinimumOverlap.Residuals.Full4.Rows0
import MinimumOverlap.Residuals.Full4.Rows1
import MinimumOverlap.Residuals.Full4.Rows2
import MinimumOverlap.Residuals.Full4.Rows3
import MinimumOverlap.Residuals.Full4.Rows4
import MinimumOverlap.Residuals.Full4.Rows5
import MinimumOverlap.Residuals.Full4.Rows6
import MinimumOverlap.Residuals.Full4.Rows7
import MinimumOverlap.Residuals.Full4.Rows8
import MinimumOverlap.Residuals.Full4.Rows9
import MinimumOverlap.Residuals.Full4.Rows10
import MinimumOverlap.Residuals.Full4.Rows11
import MinimumOverlap.Residuals.Full4.Rows12
import MinimumOverlap.Residuals.Full4.Rows13
import MinimumOverlap.Residuals.Full4.Rows14
import MinimumOverlap.Residuals.Full4.Rows15
import MinimumOverlap.Residuals.Full4.Rows16
import MinimumOverlap.Residuals.Full4.Rows17
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source4
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem completeRows : consecutive (fun i => packedRowOK i=true) 143 0 :=
  ⟨full0, full1, full2, full3, full4, full5, full6, full7, full8, full9, full10, full11, full12, full13, full14, full15, full16, full17, full18, full19, full20, full21, full22, full23, full24, full25, full26, full27, full28, full29, full30, full31, full32, full33, full34, full35, full36, full37, full38, full39, full40, full41, full42, full43, full44, full45, full46, full47, full48, full49, full50, full51, full52, full53, full54, full55, full56, full57, full58, full59, full60, full61, full62, full63, full64, full65, full66, full67, full68, full69, full70, full71, full72, full73, full74, full75, full76, full77, full78, full79, full80, full81, full82, full83, full84, full85, full86, full87, full88, full89, full90, full91, full92, full93, full94, full95, full96, full97, full98, full99, full100, full101, full102, full103, full104, full105, full106, full107, full108, full109, full110, full111, full112, full113, full114, full115, full116, full117, full118, full119, full120, full121, full122, full123, full124, full125, full126, full127, full128, full129, full130, full131, full132, full133, full134, full135, full136, full137, full138, full139, full140, full141, full142, trivial⟩

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  no_cut_residual model rfl cached cached_ok Leaf4.cfg rfl Leaf4.rowAt matrixWeight
    Leaf4.positive_semidefinite (by decide +kernel) completeRows x

theorem outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := outer_model_bound model lo hi ((380635951724713:ℚ)/10^15)
    (by decide +kernel) physical_residual hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source4
