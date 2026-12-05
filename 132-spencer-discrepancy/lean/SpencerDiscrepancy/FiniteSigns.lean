import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Finite products of biased signs and their exponential moments. -/

open scoped BigOperators

namespace SpencerDiscrepancy

noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

def weight (u : ℝ) (b : Bool) : ℝ := if b then (1 + u) / 2 else (1 - u) / 2

def prob {n : ℕ} (u : Fin n → ℝ) (e : Fin n → Bool) : ℝ := ∏ j, weight (u j) (e j)

theorem weight_nonneg {u : ℝ} (hu : |u| ≤ 1) (b : Bool) : 0 ≤ weight u b := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  cases b <;> simp [weight] <;> linarith

theorem prob_nonneg {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, |u j| ≤ 1) (e : Fin n → Bool) :
    0 ≤ prob u e := Finset.prod_nonneg fun j _ ↦ weight_nonneg (hu j) _

theorem sum_prob {n : ℕ} (u : Fin n → ℝ) : ∑ e, prob u e = 1 := by
  unfold prob
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro j _
  simp [weight]
  ring

theorem mgf_factor {n : ℕ} (u : Fin n → ℝ) (a : Fin n → Bool → ℝ) :
    ∑ e, prob u e * Real.exp (∑ j, a j (e j)) =
      ∏ j, ∑ b : Bool, weight (u j) b * Real.exp (a j b) := by
  simp only [prob, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦ weight (u j) b * Real.exp (a j b))).symm

theorem mgf_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, |u j| ≤ 1)
    (a : Fin n → Bool → ℝ) (c : Fin n → ℝ)
    (hc : ∀ j, ∑ b : Bool, weight (u j) b * Real.exp (a j b) ≤ Real.exp (c j)) :
    ∑ e, prob u e * Real.exp (∑ j, a j (e j)) ≤ Real.exp (∑ j, c j) := by
  rw [mgf_factor, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (weight_nonneg (hu j) _) (Real.exp_pos _).le) (fun j _ ↦ hc j)

theorem uniform_mgf {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1) (t : ℝ) :
    ∑ e, prob (fun _ ↦ 0) e * Real.exp (t * ∑ j, a j * sign (e j)) ≤
      Real.exp (n * t ^ 2 / 2) := by
  have hc (j : Fin n) : ∑ b : Bool, weight 0 b * Real.exp (t * (a j * sign b)) ≤
      Real.exp (t ^ 2 / 2) := by
    calc
      _ = Real.cosh (t * a j) := by
        simp [weight, sign, Real.cosh_eq]
        ring
      _ ≤ _ := (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by
        have hsq : (a j) ^ 2 ≤ 1 := by
          have := sq_le_sq' (abs_le.mp (ha j)).1 (abs_le.mp (ha j)).2
          simpa using this
        rw [mul_pow]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]))
  simpa [Finset.mul_sum, mul_div_assoc] using mgf_le (fun _ : Fin n ↦ 0)
    (by simp) (fun j b ↦ t * (a j * sign b)) (fun _ ↦ t ^ 2 / 2) hc

end

end SpencerDiscrepancy
