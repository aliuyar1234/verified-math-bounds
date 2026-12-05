import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

open Finset

namespace Bloch

/-- Each pair records the turning budget for a conditional stage and the
clearance available under that budget. The first stage is unconditional. -/
noncomputable def certifiedClearance (initial : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => initial
  | (budget, next) :: rest => min (initial + budget) (certifiedClearance next rest)

theorem clearance_of_stages {J R initial : ℝ} (stages : List (ℝ × ℝ))
    (hJ : 0 ≤ J) (hi : initial + J ≤ R)
    (hs : ∀ p ∈ stages, J ≤ p.1 → p.2 + J ≤ R) :
    certifiedClearance initial stages ≤ R := by
  induction stages generalizing initial with
  | nil => exact (le_add_of_nonneg_right hJ).trans hi
  | cons p tail ih =>
    rcases p with ⟨b, next⟩
    by_cases hj : J ≤ b
    · exact (min_le_right _ _).trans (ih (hs _ (.head _) hj) (fun p hp => hs _ (.tail _ hp)))
    · exact (min_le_left _ _).trans (by linarith [lt_of_not_ge hj])

/-- Interpolation preserves each sector lower bound, even when different
corners attain the smallest bound at different sectors. -/
theorem corner_lower_bound {ι κ : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (corner : ι → ℝ) (row : κ → ι → ℝ)
    (hcorner : ∀ j i, corner i ≤ row j i) (j : κ) :
    ∑ i, w i * corner i ≤ ∑ i, w i * row j i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcorner j i) (hw i)

/-- The same interpolated center works for every image direction. -/
theorem corner_projected_clearance {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {ρ : ι → ℝ} {center : ι → ℂ}
    {ξ : ℂ} {C R : ℝ} (hc : ∀ i, C ≤ ρ i - (center i * starRingEnd ℂ ξ).re)
    (hρ : ∑ i, w i * ρ i ≤ R) :
    C ≤ R - ((∑ i, w i • center i) * starRingEnd ℂ ξ).re := by
  have hh := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (hc i) (hw i))
  simp only [← sum_mul, hs, one_mul, mul_sub, sum_sub_distrib] at hh
  rw [sum_mul, Complex.re_sum]
  have proj (i : ι) : (w i • center i * starRingEnd ℂ ξ).re =
      w i * (center i * starRingEnd ℂ ξ).re := by rw [smul_mul_assoc, Complex.real_smul, Complex.re_ofReal_mul]
  simp_rw [proj]
  linarith

end Bloch
