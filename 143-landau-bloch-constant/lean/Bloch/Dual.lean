import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset

namespace Bloch

/-- A nonnegative combination of verified rows lower bounds a radial objective.
The coordinates in L survive as slopes. All remaining coordinates are charged
against their individual absolute bounds. -/
theorem dual_plane {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (K L : Finset κ)
    (hL : L ⊆ K) (a : ι → κ → ℝ) (b y : ι → ℝ) (u x cap : κ → ℝ)
    (hy : ∀ i ∈ I, 0 ≤ y i) (hrow : ∀ i ∈ I, ∑ k ∈ K, a i k * x k ≤ b i)
    (hx : ∀ k ∈ K \ L, |x k| ≤ cap k) :
    (∑ k ∈ L, (u k + ∑ i ∈ I, y i * a i k) * x k) -
      (∑ k ∈ K \ L, |u k + ∑ i ∈ I, y i * a i k| * cap k) -
      ∑ i ∈ I, y i * b i ≤ ∑ k ∈ K, u k * x k := by
  let v k := u k + ∑ i ∈ I, y i * a i k
  have hh : ∑ i ∈ I, y i * (∑ k ∈ K, a i k * x k) ≤ ∑ i ∈ I, y i * b i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow _ hi) (hy _ hi)
  have he : ∑ k ∈ K, v k * x k = (∑ k ∈ K, u k * x k) +
      ∑ i ∈ I, y i * (∑ k ∈ K, a i k * x k) := by
    simp only [v, add_mul, sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hl : ∑ k ∈ K \ L, -( |v k| * cap k) ≤ ∑ k ∈ K \ L, v k * x k := by
    apply sum_le_sum
    intro k hk
    have H := mul_le_mul_of_nonneg_left (hx k hk) (abs_nonneg (v k))
    rw [← abs_mul] at H
    linarith [neg_abs_le (v k * x k)]
  rw [sum_neg_distrib] at hl
  have split := sum_sdiff hL (f := fun k => v k * x k)
  change (∑ k ∈ L, v k * x k) - (∑ k ∈ K \ L, |v k| * cap k) - _ ≤ _
  linarith

/-- Lower rounding of a row coefficient costs its width times the coordinate cap. -/
theorem row_rounding {x a lo hi cap : ℝ} (hl : lo ≤ a) (hh : a ≤ hi) (hx : |x| ≤ cap) :
    lo*x ≤ a*x + cap*(hi-lo) := by
  have bound := mul_le_mul (sub_le_sub_right hh lo) hx (abs_nonneg x) (sub_nonneg.mpr (hl.trans hh))
  have sg := mul_le_mul_of_nonneg_left (neg_abs_le x) (sub_nonneg.mpr hl)
  nlinarith only [bound, sg]

end Bloch
