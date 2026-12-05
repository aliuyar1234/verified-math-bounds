import MinimumOverlap.Models.Source1
import MinimumOverlap.PaidBound
import MinimumOverlap.TunedData

namespace MinimumOverlap.Certificate.Source1
open Forms
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem tuned_check : paidCheck model payments thetaCredit lo hi ((380635951724713:ℚ)/10^15)=true := by decide +kernel

theorem tuned_bound (ps : ∀ x : ℕ → ℝ, 0 ≤ value model.remainder x)
    {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := paid_bound model payments thetaCredit lo hi ((380635951724713:ℚ)/10^15) tuned_check ps hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source1
