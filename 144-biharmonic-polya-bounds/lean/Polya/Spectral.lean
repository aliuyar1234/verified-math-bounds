import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace Polya

/-- Here μ can be the measure with density |û|² and z the Fourier multiplier |η|². -/
theorem buckling_cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : α → ℝ) (h0 : Integrable (fun _ : α => (1:ℝ)) μ)
    (h1 : Integrable z μ) (h2 : Integrable (fun x => z x ^ 2) μ) :
    (∫ x, z x ∂μ)^2 ≤ (∫ _ : α, (1:ℝ) ∂μ) * ∫ x, z x^2 ∂μ := by
  let m := ∫ _ : α, (1:ℝ) ∂μ
  let b := ∫ x, z x ∂μ
  let c := ∫ x, z x^2 ∂μ
  have H (t : ℝ) : 0 ≤ c - (2*t)*b + t^2*m := by
    have h : 0 ≤ ∫ x, (z x-t)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (z x-t))
    simp_rw [show ∀ x, (z x-t)^2 = z x^2-(2*t)*z x+t^2*1 by intro x; ring] at h
    have hsub : Integrable (fun x => z x^2-(2*t)*z x) μ := h2.sub (h1.const_mul (2*t))
    rw [integral_add hsub (h0.const_mul (t^2)),
      integral_sub h2 (h1.const_mul (2*t)), integral_const_mul, integral_const_mul] at h
    exact h
  have hd := discrim_le_zero (a := m) (b := -(2*b)) (c := c) (fun t => by
    nlinarith only [H t])
  change b^2 ≤ m*c
  unfold discrim at hd
  nlinarith only [hd]

def shifted (q₀ q₁ q₂ : ℝ) : ℝ := q₀-4*q₁+4*q₂

theorem shifted_pencil_identity (q₀ q₁ q₂ : ℝ) :
    shifted q₀ q₁ q₂ - q₀ = 4*(q₂-q₁) := by unfold shifted; ring

theorem shifted_symbol (z : ℝ) : shifted 1 z (z^2) = (2*z-1)^2 := by unfold shifted; ring

/-- Equality of the actual admissible trial spaces, for both kinds of cutoff. -/
theorem shifted_inertia {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q₀ q₁ q₂ : V → ℝ) :
    {S : Submodule ℝ V | ∀ u ∈ S, shifted (q₀ u) (q₁ u) (q₂ u) ≤ q₀ u} =
    {S : Submodule ℝ V | ∀ u ∈ S, q₂ u ≤ q₁ u} ∧
    {S : Submodule ℝ V | ∀ u ∈ S, u ≠ 0 → shifted (q₀ u) (q₁ u) (q₂ u) < q₀ u} =
    {S : Submodule ℝ V | ∀ u ∈ S, u ≠ 0 → q₂ u < q₁ u} := by
  constructor <;> ext S <;> simp only [Set.mem_ofPred_eq, shifted] <;> constructor
  · intro h u hu; linarith [h u hu]
  · intro h u hu; linarith [h u hu]
  · intro h u hu hne; linarith [h u hu hne]
  · intro h u hu hne; linarith [h u hu hne]

/-- These are inequalities of quadratic forms on each vector of the low subspace. -/
theorem buckling_low_forms {q₀ q₁ q₂ : ℝ} (h₀ : 0 ≤ q₀) (h₂ : 0 ≤ q₂)
    (hCS : q₁^2 ≤ q₀*q₂) (hcut : shifted q₀ q₁ q₂ ≤ q₀) :
    0 ≤ shifted q₀ q₁ q₂ ∧ shifted q₀ q₁ q₂ ≤ q₀ ∧ q₂ ≤ q₁ ∧ q₁ ≤ q₀ := by
  have h21 : q₂ ≤ q₁ := by unfold shifted at hcut; linarith
  have h10 : q₁ ≤ q₀ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < q₁ by linarith),
      mul_nonneg h₀ (sub_nonneg.mpr h21)]
  refine ⟨?_,hcut,h21,h10⟩
  unfold shifted
  by_contra! h
  have h1 : 0 < 4*q₁ := by linarith
  nlinarith [sq_nonneg (q₀-4*q₂), mul_pos (show 0 < 4*q₁-(q₀+4*q₂) by linarith)
    (show 0 < 4*q₁+(q₀+4*q₂) by linarith)]

theorem trace_word_cycle {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    (A*B*C*D).trace.re = (B*C*D*A).trace.re := by
  simpa only [mul_assoc] using congrArg Complex.re (Matrix.trace_mul_comm A (B*C*D))

theorem trace_word_reversal {ι : Type*} [Fintype ι] {A B C D : Matrix ι ι ℂ}
    (a : A.IsHermitian) (b : B.IsHermitian) (c : C.IsHermitian) (d : D.IsHermitian) :
    (A*B*C*D).trace.re = (D*C*B*A).trace.re := by
  have H := Matrix.trace_conjTranspose (A*B*C*D)
  simp only [Matrix.conjTranspose_mul, a.eq, b.eq, c.eq, d.eq] at H
  simpa [mul_assoc] using (congrArg Complex.re H).symm

theorem trace_triple_reversal {ι : Type*} [Fintype ι] {A B C : Matrix ι ι ℂ}
    (a : A.IsHermitian) (b : B.IsHermitian) (c : C.IsHermitian) :
    (A*B*C).trace.re = (C*B*A).trace.re := by
  have H := Matrix.trace_conjTranspose (A*B*C)
  simp only [Matrix.conjTranspose_mul, a.eq, b.eq, c.eq] at H
  simpa [mul_assoc] using (congrArg Complex.re H).symm

/-- A joint Gram retaining the cross entries between different derivative orders. -/
theorem joint_derivatives {E W T J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Finite W] [Finite T] [Finite J] (w : W → E) (columns : T → J → E) :
    (Matrix.gram ℂ (Sum.elim w (fun tj : T × J => columns tj.1 tj.2))).PosSemidef :=
  Matrix.posSemidef_gram _ _

/-- Pullback of a positive middle operator by the matrix of columns. Covers H, I-H,
the intermediate-energy defect and the low buckling difference. -/
theorem weighted_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : Matrix ι ι ℂ} (h : H.PosSemidef) (C : Matrix ι κ ℂ) :
    (C.conjTranspose * H * C).PosSemidef := h.conjTranspose_mul_mul_same C

theorem projected_gram {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Finite J] (P : E →ₗ[ℂ] E) (w : J → E) :
    (Matrix.gram ℂ (fun j => w j - P (w j))).PosSemidef := Matrix.posSemidef_gram _ _

def tangentFactor (l i : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l-1), ((l-i : ℕ)*(j+1) - l*(j+1-i) : ℕ) * y^j

theorem polynomial_tangent {l i : ℕ} (hl : 2 ≤ l) (hu : l ≤ 4) (hi : i ≤ l)
    {y : ℝ} (hy : 0 ≤ y) :
    (l:ℝ)-i+i*y^l-l*y^i = (y-1)^2*tangentFactor l i y ∧
    0 ≤ (l:ℝ)-i+i*y^l-l*y^i := by
  have hid : (l:ℝ)-i+i*y^l-l*y^i = (y-1)^2*tangentFactor l i y := by
    interval_cases l <;> interval_cases i <;>
      norm_num [tangentFactor, Finset.sum_range_succ] <;> ring
  exact ⟨hid, hid ▸ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => by positivity)⟩

theorem transition_weights (x y : ℝ) :
    (1-x)^2-(1-y)^2 = (y-x)*(2-x-y) ∧
    x*(1-x)-y*(1-y) = (y-x)*(x+y-1) := by constructor <;> ring

theorem transition_high_enlargement {x y h : ℝ} (hx : x ≤ 1) (hy : 1 ≤ y)
    (hh : 0 ≤ h) : (1-x)*h/(y-x) ≤ h := by
  rcases eq_or_lt_of_le (hx.trans hy) with he|hlt
  · simp [← he, hh]
  · apply (div_le_iff₀ (sub_pos.mpr hlt)).2
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hy)]

end Polya

