module

public import HerzogSchonheim.Sections
public import HerzogSchonheim.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The finite summation in the last step of Theorem 94

The estimates on ordinary and affine fibers, the weighted comparison,
and the level bounds are explicit hypotheses below. This module proves
the deduction from those estimates, for any number of marked steps.
-/

public section
namespace HerzogSchonheim

open Finset
variable {ι : Type*}

private theorem finite_loss (j m : ℕ) (h : j ≤ m) :
    ∑ k ∈ range m, (1 / 3 : ℚ) * (2 / 3) ^ k * (if k < j then 1 else 0) =
      1 - (2 / 3 : ℚ) ^ j := by
  have he : (range m).filter (· < j) = range j := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, he]
  clear he h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private theorem finite_504 (m : ℕ) :
    ∑ k ∈ range m, (1 / 3 : ℚ) * (2 / 3) ^ k * (1 / 504) ^ (k + 1) =
      (1 / 1510 : ℚ) * (1 - (2 / 3 * (1 / 504)) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ (2 / 3 * (1 / 504) : ℚ), mul_pow]
    ring

/-- The loss at all levels together is at most B/1510. -/
theorem sum_level_loss (S : Finset ι) (j : ι → ℕ) (w : ι → ℚ) {B : ℚ}
    (hb : 0 ≤ B)
    (level : ∀ k : ℕ, (∑ i ∈ S with k < j i, w i) ≤ (1 / 504 : ℚ) ^ (k + 1) * B) :
    ∑ i ∈ S, (1 - (2 / 3 : ℚ) ^ j i) * w i ≤ (1 / 1510 : ℚ) * B := by
  let m := S.sup j
  let c (k : ℕ) := (1 / 3 : ℚ) * (2 / 3) ^ k
  calc
    _ = ∑ k ∈ range m, c k * (∑ i ∈ S with k < j i, w i) := by
      simp_rw [sum_filter, mul_sum]
      rw [sum_comm (s := range m)]
      apply sum_congr rfl
      intro i hi
      rw [← finite_loss (j i) m (le_sup hi), sum_mul]
      apply sum_congr rfl
      intro k _
      by_cases h : k < j i <;> simp [h, c]
    _ ≤ ∑ k ∈ range m, c k * ((1 / 504 : ℚ) ^ (k + 1) * B) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (level k) (by unfold c; positivity)
    _ = (1 / 1510 : ℚ) * (1 - (2 / 3 * (1 / 504)) ^ m) * B := by
      simp_rw [← mul_assoc, ← sum_mul]
      exact congrArg (· * B) (finite_504 m)
    _ ≤ (1 / 1510 : ℚ) * B := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

/-- The final estimate for positive active mass. Here o and a are fractions
of ordinary and affine K-fibers. The three numerical inputs correspond to
(90), the combination of (87) with (91), and the shifted level estimates. -/
theorem discount_contradiction (S : Finset ι) (j : ι → ℕ) (w : ι → ℚ)
    {o a : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ a) (active : 0 < o + a)
    (packing : 9 / 100 * o + 2 / 100 * a ≤ 3 / 4 * (1 + 9 / 10) * ∑ i ∈ S, w i)
    (weighted : 5 / 8 * (∑ i ∈ S, (2 / 3 : ℚ) ^ j i * w i) ≤ 121 / 200 * ∑ i ∈ S, w i)
    (levels : ∀ k : ℕ, 3 / 4 * (∑ i ∈ S with k < j i, w i) ≤
      21 / 10 * (1 / 504 : ℚ) ^ (k + 1) * (o + 5 / 28 * a)) : False := by
  have hf : 0 < ∑ i ∈ S, w i := by linarith
  have h92 : (∑ i ∈ S, (2 / 3 : ℚ) ^ j i * w i) ≤ 121 / 125 * ∑ i ∈ S, w i :=
    by linarith
  have h94 : (∑ i ∈ S, (1 - (2 / 3 : ℚ) ^ j i) * w i) ≤ 3 / 100 * ∑ i ∈ S, w i := by
    have hu := sum_level_loss S j w (B := 4 / 3 * (21 / 10) * (o + 5 / 28 * a))
      (by positivity) (fun k => by linarith only [levels k])
    linarith only [hu, ho, ha, packing]
  have hsum : (∑ i ∈ S, w i) ≤ 499 / 500 * ∑ i ∈ S, w i := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib] at h94
    linarith only [h94, h92]
  linarith only [hf, hsum]

/-- The same deduction using the actual modified density for the local
threshold and for the pair of affine divisors. -/
theorem discount_from_theta {p : ℕ} (hp : p = 11 ∨ p = 13)
    (S : Finset ι) (j : ι → ℕ) (w : ι → ℚ)
    {o a : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ a) (active : 0 < o + a)
    (packing : 9 / 100 * o + 2 / 100 * a ≤ 3 / 4 * (1 + 9 / 10) * ∑ i ∈ S, w i)
    (weighted : 5 / 8 * (∑ i ∈ S, (2 / 3 : ℚ) ^ j i * w i) ≤ 121 / 200 * ∑ i ∈ S, w i)
    (levels : ∀ k : ℕ, 3 / 4 * (∑ i ∈ S with k < j i, w i) ≤
      Theta.cost p * (1 / 504 : ℚ) ^ (k + 1) * (o + Theta.prob p Theta.affine * a)) : False := by
  obtain ⟨hc, he⟩ := Theta.final_bounds hp
  apply discount_contradiction S j w ho ha active packing weighted
  intro k
  have h := levels k
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.le (by positivity)) (by positivity))

end HerzogSchonheim
