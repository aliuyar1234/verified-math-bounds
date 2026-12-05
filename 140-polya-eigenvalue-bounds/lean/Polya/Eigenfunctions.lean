import Polya.Plancherel
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Polya
open Finset
open scoped ComplexConjugate

/-- Hilbert-space realization of the low eigenfunctions. The plane wave has
unit norm on the normalized domain. The final field is weak integration by
parts against that wave, component by component. -/
structure EigenfunctionRealization {n k : ℕ} (d : DirichletFourierData n k)
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  u : Fin k → G
  orthonormal : Orthonormal ℂ u
  gradient : Fin n → Fin k → G
  compression : ∀ j l i, inner ℂ (u l) (gradient j i) = d.A j l i
  energy : ∀ i l, ∑ j, inner ℂ (gradient j i) (gradient j l) =
    if i=l then (d.coords.x i:ℂ) else 0
  wave : Frequency n → G
  unit : ∀ ξ, ‖wave ξ‖ = 1
  coefficient : ∀ ξ i, inner ℂ (u i) (wave ξ) = d.z ξ i
  weak_derivative : ∀ ξ j i, inner ℂ (gradient j i) (wave ξ) = (ξ j:ℂ)*d.z ξ i

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
theorem occupation_le_one (ξ : Frequency n) : ∑ i, ‖d.z ξ i‖^2 ≤ 1 := by
  simpa [s.coefficient,s.unit] using s.orthonormal.sum_inner_products_le (s := Finset.univ) (s.wave ξ)

def synth (w : Fin k → ℂ) : G := ∑ i, w i • s.u i
def derivColumn (j : Fin n) (w : Fin k → ℂ) : G := ∑ i, w i • s.gradient j i

theorem synth_energy (w : Fin k → ℂ) :
    ∑ j, ‖s.derivColumn j w‖^2 = ∑ i, d.coords.x i*‖w i‖^2 := by
  have H : ∑ j, inner ℂ (s.derivColumn j w) (s.derivColumn j w) =
      ∑ i, ((d.coords.x i*‖w i‖^2:ℝ):ℂ) := by
    simp only [derivColumn,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc,← Finset.mul_sum,s.energy]
    classical
    simp [mul_ite,Complex.conj_mul',mul_comm]
    rw [Complex.mul_conj']; push_cast; ring
  simpa [← Complex.ofReal_pow] using congrArg Complex.re H

theorem plane_gradient (ξ : Frequency n) (w : Fin k → ℂ) (j : Fin n) :
    inner ℂ (s.derivColumn j w) (s.wave ξ) = (ξ j:ℂ)*inner ℂ (s.synth w) (s.wave ξ) := by
  simp [synth,derivColumn,sum_inner,inner_smul_left,s.weak_derivative,s.coefficient,Finset.mul_sum,mul_left_comm]

theorem compressed_current (w : Fin k → ℂ) (j : Fin n) :
    inner ℂ (s.synth w) (s.derivColumn j w) = fourierQuadratic (d.A j) w := by
  simp [synth,derivColumn,fourierQuadratic,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    s.compression,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
  rw [Finset.sum_comm]

end EigenfunctionRealization
end Polya
