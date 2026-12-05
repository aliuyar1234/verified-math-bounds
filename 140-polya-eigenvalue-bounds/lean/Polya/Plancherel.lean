import Polya.FourierData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace Polya
open MeasureTheory Matrix Finset
open scoped ComplexConjugate

/-- Finite Fourier quadratic form with the conjugate in the bra. -/
def fourierQuadratic {k : ℕ} (C : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) : ℂ :=
  ∑ i, ∑ j, C i j * (z j * conj (z i))

/-- Entrywise Plancherel extends to any finite matrix observable. -/
theorem integrate_quadratic {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (z : X → Fin k → ℂ) (w : X → ℂ) (A C : Matrix (Fin k) (Fin k) ℂ)
    (hi : ∀ i j, Integrable (fun x => w x*(z x j*conj (z x i))) μ)
    (hq : ∀ i j, (∫ x, w x*(z x j*conj (z x i)) ∂μ) = A j i) :
    (∫ x, w x*fourierQuadratic C (z x) ∂μ) = (C*A).trace := by
  let F := fun (i j : Fin k) (x : X) => C i j*(w x*(z x j*conj (z x i)))
  have he (x) : w x*fourierQuadratic C (z x) = ∑ i, ∑ j, F i j x := by
    unfold fourierQuadratic F
    simp only [Finset.mul_sum,mul_left_comm]
  have hI (i j) : Integrable (F i j) μ := (hi i j).const_mul _
  have rowI (i) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finsetSum _ (fun j _ => hI i j)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => rowI i)]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)]
  simp only [F,integral_const_mul,hq,Matrix.trace,Matrix.mul_apply,Matrix.diag_apply]

namespace DirichletFourierData
variable {n k : ℕ} (d : DirichletFourierData n k)

theorem mass_quadratic (C : Matrix (Fin k) (Fin k) ℂ) :
    (∫ x, fourierQuadratic C (d.z x)) = (d.κ:ℂ)*C.trace := by
  have hh := integrate_quadratic d.z (fun _ => 1) ((d.κ:ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) C
    (fun i j => by simpa using d.mass_integrable j i)
    (fun i j => by simpa [Matrix.one_apply,apply_ite] using d.mass_identity j i)
  simpa [Matrix.mul_smul,Matrix.trace_smul] using hh

theorem signed_quadratic (j : Fin n) (C : Matrix (Fin k) (Fin k) ℂ) :
    (∫ ξ, (ξ j : ℂ)*fourierQuadratic C (d.z ξ)) = (d.κ:ℂ)*(C*d.A j).trace := by
  have hh := integrate_quadratic d.z (fun ξ => (ξ j:ℂ)) ((d.κ:ℂ) • d.A j) C
    (fun i l => by simpa [mul_assoc] using d.current_integrable j l i)
    (fun i l => by simpa [mul_assoc] using d.current_identity j l i)
  simpa [Matrix.mul_smul,Matrix.trace_smul] using hh

theorem kinetic_quadratic (C : Matrix (Fin k) (Fin k) ℂ) :
    (∫ ξ, (‖ξ‖^2:ℝ)*fourierQuadratic C (d.z ξ)) =
      (d.κ:ℂ)*(C*Matrix.diagonal (fun i => (d.coords.x i:ℂ))).trace := by
  have hh := integrate_quadratic d.z (fun ξ => ((‖ξ‖^2:ℝ):ℂ))
    ((d.κ:ℂ) • Matrix.diagonal (fun i => (d.coords.x i:ℂ))) C
    (fun i l => by simpa [mul_assoc] using d.kinetic_integrable l i)
    (fun i l => by
      by_cases h : l=i <;> simpa [h,Matrix.diagonal_apply,mul_assoc] using d.kinetic_identity l i)
  simpa [Matrix.mul_smul,Matrix.trace_smul] using hh

end DirichletFourierData
end Polya
