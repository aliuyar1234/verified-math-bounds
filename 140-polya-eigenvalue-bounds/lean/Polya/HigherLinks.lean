import Polya.SpectralMoments

noncomputable section
namespace Polya.DirichletFourierData
open Finset Matrix MeasureTheory
open scoped ComplexConjugate
variable {n k : ℕ} (d : DirichletFourierData n k)

private theorem arbitrary_current_integrable (j : Fin n) (C : Matrix (Fin k) (Fin k) ℂ) :
    Integrable (fun ξ => (ξ j:ℂ)*fourierQuadratic C (d.z ξ)) := by
  unfold fourierQuadratic
  simp_rw [Finset.mul_sum,mul_left_comm ((_:Frequency n) j:ℂ) (C _ _),← mul_assoc ((_:Frequency n) j:ℂ)]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => (d.current_integrable j l i).const_mul _))

theorem signed_sum (C : Fin n → Matrix (Fin k) (Fin k) ℂ) :
    (∫ ξ, ∑ j, ξ j*(fourierQuadratic (C j) (d.z ξ)).re) =
      d.κ*(∑ j, (C j*d.A j).trace).re := by
  have intj (j) : Integrable (fun ξ : Frequency n => ξ j*(fourierQuadratic (C j) (d.z ξ)).re) := by
    simpa using (d.arbitrary_current_integrable j (C j)).re
  rw [integral_finsetSum _ (fun j _ => intj j)]
  simp only [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := (integral_re (d.arbitrary_current_integrable j (C j))).trans
    (congrArg Complex.re (d.signed_quadratic j (C j)))
  simpa using h

/-- All two-energy transition moments, for arbitrary powers a and b. -/
theorem transition_trace (a b : ℕ) :
    (∑ j, (d.spectralWeight a*d.A j*d.spectralWeight b*d.A j).trace).re =
      d.coords.K (fun x y => x^a*y^b) := by
  have diag (j i) :
      (d.spectralWeight a*d.A j*d.spectralWeight b*d.A j) i i =
        ∑ l, (((d.coords.x i)^a*(d.coords.x l)^b*‖d.A j l i‖^2:ℝ):ℂ) := by
    rw [Matrix.mul_apply]
    simp only [spectralWeight,Matrix.mul_diagonal,Matrix.diagonal_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [← (d.hermitian j).apply i l]
    push_cast
    rw [show (‖d.A j l i‖:ℂ)^2 = star (d.A j l i) * d.A j l i by simpa using (Complex.conj_mul' (d.A j l i)).symm]
    ring
  simp only [Complex.re_sum,Matrix.trace,Matrix.diag_apply,diag,Complex.ofReal_re,Coordinates.K,
    d.coordinate_pairing,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem signed_transition (a b : ℕ) :
    (∫ ξ, ∑ j, ξ j*(fourierQuadratic (d.spectralWeight a*d.A j*d.spectralWeight b) (d.z ξ)).re) =
      d.κ*d.coords.K (fun x y => x^a*y^b) := by
  rw [d.signed_sum,d.transition_trace]

/-- The signed fourth-current link uses precisely the same trace as the
unsigned fourth moment. It follows using one weak derivative. -/
theorem fourth_current_link :
    (∫ ξ, ∑ j, ξ j*(fourierQuadratic (momentumSquare d.A*d.A j) (d.z ξ)).re) =
    ∫ ξ, (fourierQuadratic ((momentumSquare d.A)^2) (d.z ξ)).re := by
  let B := momentumSquare d.A
  have h : Integrable (fun ξ => fourierQuadratic (B^2) (d.z ξ)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (d.mass_integrable j i).const_mul _))
  have mass := (integral_re h).trans (congrArg Complex.re (d.mass_quadratic (B^2)))
  rw [d.signed_sum]
  change (∫ ξ, (fourierQuadratic (B^2) (d.z ξ)).re) = _ at mass
  rw [mass]
  have id : (∑ j, (B*d.A j*d.A j).trace) = (B^2).trace := by
    simp_rw [Matrix.mul_assoc,← sq]
    rw [← Matrix.trace_sum,← Finset.mul_sum]
    change (B*B).trace = (B^2).trace
    rw [sq]
  change _*(∑ j, (B*d.A j*d.A j).trace).re = _
  rw [id]; simp

end Polya.DirichletFourierData

