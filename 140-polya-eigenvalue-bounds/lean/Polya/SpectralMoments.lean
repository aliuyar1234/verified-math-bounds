import Polya.Plancherel
import Polya.TraceBounds

noncomputable section
namespace Polya
open Matrix Finset MeasureTheory
open scoped ComplexConjugate

namespace DirichletFourierData
variable {n k : ℕ} (d : DirichletFourierData n k)

/-- Unnormalized local spectral moments; the zeroth moment is f. -/
def energyMoment (a : ℕ) (ξ : Frequency n) := ∑ i, d.coords.x i^a * ‖d.z ξ i‖^2

def spectralWeight (a : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i => (d.coords.x i:ℂ)^a

def current (j : Fin n) (ξ : Frequency n) := (fourierQuadratic (d.A j) (d.z ξ)).re

def compressedEnergy (ξ : Frequency n) :=
  (fourierQuadratic (∑ j, d.A j^2) (d.z ξ)).re

theorem spectralWeight_eval (a : ℕ) (ξ : Frequency n) :
    fourierQuadratic (d.spectralWeight a) (d.z ξ) = (d.energyMoment a ξ:ℂ) := by
  simp [fourierQuadratic,spectralWeight,Matrix.diagonal_apply,energyMoment,ite_mul,Complex.mul_conj']

theorem re_quadratic_integrable (C : Matrix (Fin k) (Fin k) ℂ) :
    Integrable (fun ξ => (fourierQuadratic C (d.z ξ)).re) := by
  apply Integrable.re (𝕜 := ℂ)
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (d.mass_integrable j i).const_mul _))

theorem t_quadratic_integrable (C : Matrix (Fin k) (Fin k) ℂ) :
    Integrable (fun ξ => ((‖ξ‖^2:ℝ):ℂ)*fourierQuadratic C (d.z ξ)) := by
  unfold fourierQuadratic
  simp_rw [Finset.mul_sum,mul_left_comm ((‖_‖^2:ℝ):ℂ) (C _ _),← mul_assoc ((‖_‖^2:ℝ):ℂ)]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (d.kinetic_integrable j i).const_mul _))

theorem energyMoment_integrable (a : ℕ) : Integrable (d.energyMoment a) := by
  simpa [d.spectralWeight_eval] using d.re_quadratic_integrable (d.spectralWeight a)

theorem kineticMoment_integrable (a : ℕ) : Integrable (fun ξ => ‖ξ‖^2 * d.energyMoment a ξ) := by
  have hh := (d.t_quadratic_integrable (d.spectralWeight a)).re
  simp only [d.spectralWeight_eval,← Complex.ofReal_mul] at hh
  exact hh

theorem energyMoment_integral (a : ℕ) :
    (∫ ξ, d.energyMoment a ξ) = d.κ*d.coords.m (fun x => x^a) := by
  have h := congrArg Complex.re (d.mass_quadratic (d.spectralWeight a))
  simp only [d.spectralWeight_eval,integral_complex_ofReal,Complex.ofReal_re] at h
  simpa [Coordinates.m,spectralWeight,← Complex.ofReal_pow] using h

theorem kineticMoment_integral (a : ℕ) :
    (∫ ξ, ‖ξ‖^2*d.energyMoment a ξ) = d.κ*d.coords.m (fun x => x^(a+1)) := by
  have h := congrArg Complex.re (d.kinetic_quadratic (d.spectralWeight a))
  simp only [d.spectralWeight_eval,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at h
  simpa [← Complex.ofReal_pow,
    spectralWeight,Matrix.diagonal_mul_diagonal,Coordinates.m,pow_succ] using h

theorem signed_current_integrable (j : Fin n) :
    Integrable (fun ξ => (ξ j:ℂ)*fourierQuadratic (d.A j) (d.z ξ)) := by
  unfold fourierQuadratic
  simp_rw [Finset.mul_sum,mul_left_comm ((_:Frequency n) j:ℂ) (d.A j _ _),← mul_assoc ((_:Frequency n) j:ℂ)]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (d.current_integrable j l i).const_mul _))

theorem current_link (j : Fin n) :
    (∫ ξ, ξ j * d.current j ξ) = d.κ*((d.A j)^2).trace.re := by
  have h := congrArg Complex.re (d.signed_quadratic j (d.A j))
  have h' := (integral_re (d.signed_current_integrable j)).trans h
  simpa [current,sq] using h'

theorem trace_current_link :
    (∫ ξ, ∑ j, ξ j*d.current j ξ) = ∫ ξ, d.compressedEnergy ξ := by
  have hi (j : Fin n) : Integrable (fun ξ => ξ j*d.current j ξ) := by
    simpa [current] using (d.signed_current_integrable j).re
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [d.current_link]
  let B : Matrix (Fin k) (Fin k) ℂ := ∑ j, d.A j^2
  have h := congrArg Complex.re (d.mass_quadratic B)
  have hc : Integrable (fun ξ => fourierQuadratic B (d.z ξ)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (d.mass_integrable j i).const_mul _))
  have h' := (integral_re hc).trans h
  simpa [compressedEnergy,B,Matrix.trace_sum,Finset.mul_sum] using h'.symm

theorem local_energy_variance (ξ : Frequency n) :
    (d.energyMoment 1 ξ)^2 ≤ d.energyMoment 0 ξ*d.energyMoment 2 ξ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖d.z ξ i‖)
    (fun i => d.coords.x i*‖d.z ξ i‖)
  simpa [energyMoment,mul_pow,pow_two, mul_assoc,mul_comm,mul_left_comm] using h

end DirichletFourierData
end Polya
