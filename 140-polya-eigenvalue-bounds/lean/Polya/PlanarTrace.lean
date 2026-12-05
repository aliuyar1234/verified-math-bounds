import Polya.Coordinates
import Polya.Exhaustion
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace Polya
open Finset Filter Topology MeasureTheory

/-- Antisymmetry cancels the low–low coordinate terms in the planar
Riesz-mean estimate. The row inequality discards a nonnegative high tail. -/
theorem planar_riesz_cut {I : Type*} [Fintype I] (x a : I → ℝ) (trans : I → I → ℝ)
    (R : ℝ) (hr : 0<R) (low : ∀ i, x i≤R) (anti : ∀ i j, trans i j = -trans j i)
    (rows : ∀ i, ∑ j, (x j-R)*trans i j ≤ 8-R*a i) :
    ∑ i, (1-x i/R)*a i ≤ 8/R^2*∑ i, (R-x i) := by
  let t := fun i j => (R-x i)*(x j-R)*trans i j
  have skew (i j) : t i j = -t j i := by
    unfold t
    rw [anti i j]
    ring
  have zero : ∑ i, ∑ j, t i j = 0 := by
    have h : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _=>skew j i)
    linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (rows i) (sub_nonneg.mpr (low i))
  have lhs (i) : (R-x i)*(∑ j, (x j-R)*trans i j)=∑ j, t i j := by simp [t,Finset.mul_sum,mul_assoc]
  simp_rw [lhs] at h
  rw [zero] at h
  have eq (i) : (R-x i)*(8-R*a i) = 8*(R-x i)-R^2*((1-x i/R)*a i) := by field_simp <;> ring
  simp_rw [eq,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
  linarith

/-- The diagonal commutator terms are nonnegative. It is enough to pass
each fixed finite low block through the Weyl limit. -/
theorem planar_trace_limit {I : Type*} [Fintype I] (x a : I → ℝ) {W : ℕ → ℝ} {w : ℝ}
    (hW : Tendsto W atTop (𝓝 w))
    (h : ∀ᶠ (R : ℕ) in atTop, ∑ i, (1-x i/(R:ℝ))*a i ≤ W R) :
    ∑ i, a i ≤ w := by
  apply le_of_tendsto_of_tendsto _ hW h
  have hz : Tendsto (fun R : ℕ => ((R:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi (i) : Tendsto (fun R : ℕ => (1-x i/(R:ℝ))*a i) atTop (𝓝 (a i)) := by
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hx : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using (h1.sub (hx.mul hz)).mul_const (a i)
  exact tendsto_finsetSum _ (fun i _=>hi i)

/-- The variable test polynomials need only be measurable and integrable
in this consequence of the inverse-energy trace budget. -/
theorem planar_inverse_test {S : Type*} [MeasurableSpace S] (μ : Measure S) (x y a b : S → ℝ)
    (pos : ∀ s, 0<x s ∧ 0<y s) (T : ℝ)
    (trace : (∫ s, (x s)⁻¹ + (y s)⁻¹ ∂μ) ≤ T)
    (ii : Integrable (fun s => (x s)⁻¹+(y s)⁻¹) μ)
    (ip : Integrable (fun s => 2*a s+2*b s-x s*(a s)^2-y s*(b s)^2) μ) :
    (∫ s, 2*a s+2*b s-x s*(a s)^2-y s*(b s)^2 ∂μ) ≤ T := by
  apply (integral_mono ip ii _).trans trace
  intro s
  have sqbound (x p : ℝ) (h : 0<x) : 2*p-x*p^2≤x⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ h]
    nlinarith [sq_nonneg (1-x*p)]
  linarith [sqbound _ (a s) (pos s).1,sqbound _ (b s) (pos s).2]

end Polya

