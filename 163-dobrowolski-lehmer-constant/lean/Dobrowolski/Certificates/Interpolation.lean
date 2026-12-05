import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Dobrowolski.Certificates

open Real Set

/-- On the part of the finite grid above five the degree profile is convex
as a function of log degree. -/
theorem log_degree_profile_convex :
    ConvexOn ℝ (Ici (5:ℝ)) (fun x => (log x/x)^3) := by
  let f (x : ℝ) := log x/x
  let f' (x : ℝ) := (1-log x)/x^2
  let f'' (x : ℝ) := (2*log x-3)/x^3
  have hd {x : ℝ} (hx : x ≠ 0) : HasDerivAt f (f' x) x := by
    convert! (Real.hasDerivAt_log hx).div (hasDerivAt_id x) hx using 1
    dsimp [f']
    field_simp
  have hdd {x : ℝ} (hx : x ≠ 0) : HasDerivAt f' (f'' x) x := by
    convert! ((hasDerivAt_log hx).const_sub 1).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx) using 1
    dsimp [f'']
    field_simp
    ring
  have hconv : ConvexOn ℝ (Ici (5:ℝ)) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ici _)
    · intro x hx
      exact (hd (by have := mem_Ici.mp hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd (by have := mem_Ici.mp (interior_subset hx); linarith)).hasDerivWithinAt
    · intro x hx
      exact (hdd (by have := mem_Ici.mp (interior_subset hx); linarith)).hasDerivWithinAt
    · intro x hx
      have h := mem_Ici.mp (interior_subset hx)
      have hl := log_le_log (by norm_num : (0:ℝ) < 5) h
      exact div_nonneg (by linarith [log_five_gt_d9]) (pow_nonneg (by linarith) _)
  exact hconv.pow (fun x hx => div_nonneg (log_nonneg (by have := mem_Ici.mp hx; linarith))
    (by have := mem_Ici.mp hx; linarith)) 3

/-- A fixed determinant branch gives an affine lower bound. Testing it
at both endpoints suffices throughout one convexity interval. -/
theorem affine_profile_cell {a b x I Q c : ℝ} (ha : 5 ≤ a) (hx : x ∈ Icc a b)
    (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hl : c*(log a/a)^3 < I-Q*a) (hr : c*(log b/b)^3 < I-Q*b) :
    c*(log x/x)^3 < I-Q*x := by
  have h₁ := log_degree_profile_convex.smul hc
  have h₂ := (convexOn_id (convex_Ici (5:ℝ))).smul hQ
  have h := (h₁.add h₂).le_max_of_mem_Icc ha (ha.trans (hx.1.trans hx.2)) hx
  change c * (log x/x)^3 + Q*x ≤ max (c*(log a/a)^3+Q*a) (c*(log b/b)^3+Q*b) at h
  linarith [h.trans_lt (max_lt (by linarith : c*(log a/a)^3+Q*a < I)
    (by linarith : c*(log b/b)^3+Q*b < I))]

/-- The factor used to pass from the affine log bound to the measure bound
is uniform whenever t is a lower bound for the logarithmic measure. -/
theorem exponential_companion {L t : ℝ} (ht : 0 ≤ t) (hL : t ≤ L) :
    L*(1+t/2+t^2/6+t^3/24) ≤ exp L-1 := by
  have hn := ht.trans hL
  have e := sum_le_exp_of_nonneg hn 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  have h2 := pow_le_pow_left₀ ht hL 2
  have h3 := pow_le_pow_left₀ ht hL 3
  nlinarith only [e, mul_nonneg hn (sub_nonneg.mpr hL),
    mul_nonneg hn (sub_nonneg.mpr h2), mul_nonneg hn (sub_nonneg.mpr h3)]

end Dobrowolski.Certificates
