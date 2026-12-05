import Polya.Spectral
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open MeasureTheory
open scoped InnerProductSpace ComplexOrder FourierTransform

namespace Polya

noncomputable abbrev FourierL2 (n : ℕ) := Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2

/-- Plancherel preserves an orthonormal family on Euclidean space. -/
theorem fourier_orthonormal {n : ℕ} {ι : Type*}
    (u : ι → Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2) (hu : Orthonormal ℂ u) :
    Orthonormal ℂ (fun i => 𝓕 (u i)) := by
  classical
  simpa only [orthonormal_iff_ite, Lp.inner_fourier_eq] using hu

/-- The unscaled occupation has mass k in Mathlib's unitary Fourier convention. -/
theorem fourier_occupation_mass {n k : ℕ}
    (u : Fin k → Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2) (hu : Orthonormal ℂ u) :
    (∫ ξ, ∑ i, ‖(𝓕 (u i) : FourierL2 n) ξ‖^2) = k := by
  have hint (i : Fin k) : Integrable (fun ξ => ‖(𝓕 (u i) : FourierL2 n) ξ‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℝ) (𝓕 (u i)) (𝓕 (u i)))
  have hone (i : Fin k) : (∫ ξ, ‖(𝓕 (u i) : FourierL2 n) ξ‖^2) = 1 := by
    simpa [real_inner_self_eq_norm_sq, hu.1 i] using
      (L2.inner_def (𝕜 := ℝ) (𝓕 (u i)) (𝓕 (u i))).symm
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp [hone]

theorem fourier_cutoff_energy {n k : ℕ}
    (u : Fin k → Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2) (hu : Orthonormal ℂ u)
    (t : EuclideanSpace ℝ (Fin n) → ℝ)
    (hi : ∀ i, Integrable (fun ξ => t ξ * ‖(𝓕 (u i) : FourierL2 n) ξ‖^2))
    (hcut : ∀ i, (∫ ξ, t ξ * ‖(𝓕 (u i) : FourierL2 n) ξ‖^2) ≤ 1) :
    (∫ ξ, t ξ * ∑ i, ‖(𝓕 (u i) : FourierL2 n) ξ‖^2) ≤ ∫ ξ, ∑ i, ‖(𝓕 (u i) : FourierL2 n) ξ‖^2 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), fourier_occupation_mass u hu]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcut i)

/-- Bessel's bound for the plane wave and its energy-normalized counterpart.
The overlap inequality is where the form-domain integration by parts enters. -/
theorem fourier_occupation_cap {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u : ι → E) (v : ι → F) (e : E) (w : F)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 < t)
    (hov : ∀ i, t*‖inner ℂ (u i) e‖^2 ≤ ‖inner ℂ (v i) w‖^2) :
    0 ≤ ∑ i, ‖inner ℂ (u i) e‖^2 ∧
    ∑ i, ‖inner ℂ (u i) e‖^2 ≤ min 1 (1/t) := by
  have h₁ := hu.sum_inner_products_le (s := Finset.univ) e
  have h₂ := hv.sum_inner_products_le (s := Finset.univ) w
  simp [he] at h₁
  simp [hw] at h₂
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, le_min h₁ ?_⟩
  apply (le_div_iff₀ ht).2
  rw [mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => hov i).trans h₂

/-- For one high transition, the coordinate and derivative columns give a
square. The lower-right enlargement uses the gap from the cutoff. -/
theorem high_transition {x y h : ℝ} (hx : x ≤ 1) (hy : 1 ≤ y) (hh : 0 ≤ h)
    (A B : ℝ) :
    let q := (1-x)*h
    0 ≤ q*(y-x)*A^2 - 2*q*A*B + h*B^2 := by
  intro q
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hx) hh
  rcases eq_or_lt_of_le (hx.trans hy) with he|hlt
  · have hx' : x=1 := by linarith
    have hz : q=0 := by simp [q,hx']
    rw [hz]; simp [mul_nonneg hh (sq_nonneg B)]
  · have hd : 0 < y-x := sub_pos.mpr hlt
    apply nonneg_of_mul_nonneg_right (a := y-x) _ hd
    have hgap : 0 ≤ h*(y-x)-q := by dsimp [q]; nlinarith [mul_nonneg hh (sub_nonneg.mpr hy)]
    nlinarith only [mul_nonneg hq (sq_nonneg ((y-x)*A-B)),
      mul_nonneg hgap (sq_nonneg B)]

/-- The two separate coordinate-transition matrix tests, for arbitrary real
linear combinations of the derivative columns. -/
theorem weighted_coordinate_transitions {ι : Type*} [Fintype ι]
    (x y A B : ι → ℝ) (low : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (high : ∀ i, 1 ≤ y i) :
    (0 ≤ ∑ i, ((1-x i)^2*(y i-x i)*(A i)^2 -
        2*(1-x i)^2*A i*B i + (1-x i)*(B i)^2)) ∧
    (0 ≤ ∑ i, ((x i*(1-x i))*(y i-x i)*(A i)^2 -
        2*(x i*(1-x i))*A i*B i + x i*(B i)^2)) := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    simpa [sq] using high_transition (low i).2 (high i)
      (sub_nonneg.mpr (low i).2) (A i) (B i)
  · apply Finset.sum_nonneg
    intro i _
    simpa only [mul_comm (1-x i) (x i)] using high_transition (low i).2 (high i)
      (low i).1 (A i) (B i)

end Polya

