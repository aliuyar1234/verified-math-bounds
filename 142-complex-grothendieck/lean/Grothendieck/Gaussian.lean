import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal BigOperators

namespace Grothendieck

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every orthonormal real coordinate has variance one half. -/
noncomputable def halfGaussian : Measure E :=
  (stdGaussian E).map (fun x : E => Real.sqrt (1/2) • x)

instance : IsProbabilityMeasure (halfGaussian E) := by
  unfold halfGaussian
  infer_instance

theorem halfGaussian_charFun (t : E) :
    charFun (halfGaussian E) t = Complex.exp (-(‖t‖ : ℂ)^2/4) := by
  rw [halfGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_mul, mul_pow]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  push_cast
  ring_nf

variable {E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

theorem halfGaussian_map_isometry (e : E ≃ₗᵢ[ℝ] F) :
    (halfGaussian E).map e = halfGaussian F := by
  unfold halfGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← stdGaussian_map e,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact e.map_smul _ x

theorem halfGaussian_from_independent {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ((Measure.pi (fun _ : ι => gaussianReal 0 (1/2))).map (WithLp.toLp 2)).map b.repr.symm =
      halfGaussian E := by
  have he : (Measure.pi (fun _ : ι => gaussianReal 0 (1/2))).map (WithLp.toLp 2) =
      halfGaussian (EuclideanSpace ℝ ι) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_pi, halfGaussian_charFun, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    push_cast
    simp
    ring_nf
    rw [← Finset.sum_mul]
    ring
  rw [he, halfGaussian_map_isometry]

noncomputable def properGaussian (d : ℕ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  halfGaussian (EuclideanSpace ℂ (Fin d))

instance (d : ℕ) : IsProbabilityMeasure (properGaussian d) := by
  unfold properGaussian
  infer_instance

theorem properGaussian_unitary (d : ℕ) (u : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    (properGaussian d).map u = properGaussian d :=
  halfGaussian_map_isometry ({ u.toLinearEquiv.restrictScalars ℝ with norm_map' := u.norm_map } :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d))

theorem complexGaussian_from_independent :
    ((Measure.pi (fun _ : Fin 2 => gaussianReal 0 (1/2))).map (WithLp.toLp 2)).map
      Complex.orthonormalBasisOneI.repr.symm = halfGaussian ℂ :=
  halfGaussian_from_independent Complex.orthonormalBasisOneI

theorem complexGaussian_rotation (a : Circle) :
    (halfGaussian ℂ).map (rotation a) = halfGaussian ℂ :=
  halfGaussian_map_isometry _

end Grothendieck
