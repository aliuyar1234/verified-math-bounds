import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Pi.Bounds

namespace Dobrowolski.PrimeCounting

open Finset Real MeasureTheory

theorem sum_log_floor {s : ℕ} (hs : 1 ≤ s) :
    (s:ℝ)*(log s-1) ≤ ∑ i ∈ Icc 1 s, log (i:ℝ) := by
  have he : (∏ i ∈ Icc 1 s, (i:ℝ)) = s.factorial := by
    rw [← Ico_add_one_right_eq_Icc,← Nat.cast_prod,prod_Ico_id_eq_factorial]
  have h := Stirling.le_log_factorial_stirling (by omega : s ≠ 0)
  rw [← he,Real.log_prod (fun i hi => by exact_mod_cast (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega))] at h
  have h₀ : 0 ≤ log (s:ℝ) := log_nonneg (by exact_mod_cast hs)
  have hπ := log_nonneg (show 1 ≤ 2*π by linarith [Real.pi_gt_three])
  linarith

theorem sum_id_exact (s : ℕ) :
    ∑ i ∈ Icc 1 s, (i:ℝ) = (s:ℝ)*((s:ℝ)+1)/2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_Icc_succ_top (show 1 ≤ s+1 by omega),ih]
    push_cast
    ring

/-- The upper integral estimate retaining the minus-one-quarter term. -/
theorem sum_weighted_log {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Icc 1 s, (i:ℝ)*log i ≤ (s:ℝ)^2*log s/2-(s:ℝ)^2/4+1/4+s*log s := by
  let f (x : ℝ) := x*log x
  let F (x : ℝ) := x^2*log x/2-x^2/4
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hm : MonotoneOn f (Set.Icc (1:ℝ) s) := by
    intro x hx y hy hxy
    exact mul_le_mul hxy (log_le_log (by linarith [hx.1]) hxy) (log_nonneg hx.1) (by linarith [hy.1])
  have hi := MonotoneOn.sum_le_integral_Ico (a := 1) (b := s) hs (by simpa only [Nat.cast_one] using hm)
  have hd {y : ℝ} (hy : y ∈ Set.uIcc (1:ℝ) s) : HasDerivAt F (f y) y := by
    rw [Set.uIcc_of_le hs'] at hy
    have hpos : 0 < y := by linarith [hy.1]
    convert! (((((hasDerivAt_id y).pow 2).mul (hasDerivAt_log hpos.ne')).div_const 2).sub
      (((hasDerivAt_id y).pow 2).div_const 4)) using 1
    dsimp [f]
    field_simp
    ring
  have hf : Continuous f := Real.continuous_mul_log
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd hy) (hf.intervalIntegrable ..)
  simp only [Nat.cast_one] at hi
  rw [he] at hi
  rw [Icc_eq_cons_Ico hs,sum_cons]
  dsimp [F,f] at hi
  simp only [one_pow,log_one,mul_zero,zero_div,zero_sub] at hi
  linarith

end Dobrowolski.PrimeCounting
