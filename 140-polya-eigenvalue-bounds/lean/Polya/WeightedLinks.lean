import Polya.HigherLinks

noncomputable section
namespace Polya.DirichletFourierData
open Finset Matrix MeasureTheory
variable {n k : ℕ} (d : DirichletFourierData n k)

theorem weight_product (a b : ℕ) :
    d.spectralWeight a*d.spectralWeight b = d.spectralWeight (a+b) := by
  simp [spectralWeight,Matrix.diagonal_mul_diagonal,pow_add]

/-- q=0 gives the full momentum Gram, q=1 the energy-weighted Gram.
Their difference is the complementary Gram. -/
def weightedMomentum (q : ℕ) := ∑ j, d.A j*d.spectralWeight q*d.A j
def gramObservable (a b q : ℕ) := d.spectralWeight a*d.weightedMomentum q*d.spectralWeight b

def weightedLocal (a b q : ℕ) (ξ : Frequency n) :=
  (fourierQuadratic (d.gramObservable a b q) (d.z ξ)).re

theorem weighted_trace (a b q : ℕ) : (d.gramObservable a b q).trace.re =
    d.coords.K (fun x y=>x^(a+b)*y^q) := by
  unfold gramObservable
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,d.weight_product,Nat.add_comm b a]
  unfold weightedMomentum
  rw [Finset.mul_sum,Matrix.trace_sum]
  simp_rw [← Matrix.mul_assoc]
  exact d.transition_trace (a+b) q

theorem weighted_local_integral (a b q : ℕ) :
    (∫ ξ, d.weightedLocal a b q ξ) = d.κ*d.coords.K (fun x y=>x^(a+b)*y^q) := by
  let C := d.gramObservable a b q
  have int : Integrable (fun ξ=>fourierQuadratic C (d.z ξ)) :=
    integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(d.mass_integrable j i).const_mul _))
  have h := (integral_re int).trans (congrArg Complex.re (d.mass_quadratic C))
  have ht := d.weighted_trace a b q
  calc
    _ = d.κ*C.trace.re := by simpa [weightedLocal,C] using h
    _ = _ := congrArg (d.κ*·) ht

theorem weighted_kinetic_integral (a b q : ℕ) :
    (∫ ξ, ‖ξ‖^2 * d.weightedLocal a b q ξ) =
      d.κ*d.coords.K (fun x y=>x^(a+b+1)*y^q) := by
  let C := d.gramObservable a b q
  have int := d.t_quadratic_integrable C
  have h := (integral_re int).trans (congrArg Complex.re (d.kinetic_quadratic C))
  have eq : C*(Matrix.diagonal fun i=>(d.coords.x i:ℂ)) = d.gramObservable a (b+1) q := by
    change (d.spectralWeight a*d.weightedMomentum q*d.spectralWeight b)*_ = _
    rw [Matrix.mul_assoc,show (Matrix.diagonal fun i=>(d.coords.x i:ℂ))=d.spectralWeight 1 by simp [spectralWeight],
      d.weight_product]
    rfl
  rw [eq] at h
  have ht := d.weighted_trace a (b+1) q
  calc
    _ = d.κ*(d.gramObservable a (b+1) q).trace.re := by
      change (∫ ξ, (((‖ξ‖^2:ℝ):ℂ)*fourierQuadratic C (d.z ξ)).re)=_ at h
      simpa only [weightedLocal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,C] using h
    _ = _ := by rw [ht,Nat.add_assoc]

end Polya.DirichletFourierData

