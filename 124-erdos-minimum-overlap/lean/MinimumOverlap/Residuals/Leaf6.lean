import MinimumOverlap.Residuals.Full6.Rows0
import MinimumOverlap.Residuals.Full6.Rows1
import MinimumOverlap.Residuals.Full6.Rows2
import MinimumOverlap.Residuals.Full6.Rows3
import MinimumOverlap.Residuals.Full6.Rows4
import MinimumOverlap.Residuals.Full6.Rows5
import MinimumOverlap.Residuals.Full6.Rows6
import MinimumOverlap.Residuals.Full6.Rows7
import MinimumOverlap.Residuals.Full6.Rows8
import MinimumOverlap.Residuals.Full6.Rows9
import MinimumOverlap.Residuals.Full6.Rows10
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source6
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem completeRows : consecutive (fun i => packedRowOK i=true) 83 0 :=
  ⟨full0, full1, full2, full3, full4, full5, full6, full7, full8, full9, full10, full11, full12, full13, full14, full15, full16, full17, full18, full19, full20, full21, full22, full23, full24, full25, full26, full27, full28, full29, full30, full31, full32, full33, full34, full35, full36, full37, full38, full39, full40, full41, full42, full43, full44, full45, full46, full47, full48, full49, full50, full51, full52, full53, full54, full55, full56, full57, full58, full59, full60, full61, full62, full63, full64, full65, full66, full67, full68, full69, full70, full71, full72, full73, full74, full75, full76, full77, full78, full79, full80, full81, full82, trivial⟩

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  no_cut_residual model rfl cached cached_ok Leaf6.cfg rfl Leaf6.rowAt matrixWeight
    Leaf6.positive_semidefinite (by decide +kernel) completeRows x

theorem outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := outer_model_bound model lo hi ((380635951724713:ℚ)/10^15)
    (by decide +kernel) physical_residual hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source6
