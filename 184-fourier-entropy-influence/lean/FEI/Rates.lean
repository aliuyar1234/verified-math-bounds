module

public import FEI.Curvature

/-! Signed speed and two restriction rates for a single coordinate of (F3). -/
@[expose] public section
noncomputable section
namespace FEI
open Real

structure BitRates (x : Bias) (t : ℝ) where
  β : ℝ
  lo : ℝ
  hi : ℝ
  lo_nn : 0 ≤ lo
  hi_nn : 0 ≤ hi
  first : lo*(-2*x.val)+hi*(2-2*x.val) = β
  second : lo*(-2*x.val)^2+hi*(2-2*x.val)^2 = bitVar x
  total : (lo+hi)*bitVar x = bitVar x + 2*(2*x.val-1)*β
  kind : (β = 2*(2*x.val-1) ∧ lo = (1-x.val)^2/x.val ∧ hi = x.val^2/(1-x.val)) ∨
    (β = exp t ∧ 2*x.val = exp t ∧ lo = 0) ∨ (β = -exp t ∧ 2-2*x.val = exp t ∧ hi = 0)
  bound : |2*x.val-1| ≤ exp t - 1
  pos : 0 < x.val
  lt : x.val < 1

end FEI
