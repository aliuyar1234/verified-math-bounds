import Polya.Eigenfunctions
import Polya.SpectralMoments
import Polya.R1Soundness
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
namespace Polya
open Finset Matrix
open scoped ComplexConjugate

theorem norm_sum_sq {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a : I → ℂ) (v : I → X) :
    ‖∑ i, a i • v i‖^2 ≤ (∑ i, ‖a i‖^2)*(∑ i, ‖v i‖^2) := by
  have h := norm_sum_le Finset.univ (fun i => a i • v i)
  simp only [norm_smul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq ..)

theorem quadratic_eq_dot {k : ℕ} (C : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) :
    fourierQuadratic C z = star z ⬝ᵥ (C *ᵥ z) := by
  simp [fourierQuadratic,dotProduct,mulVec,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem hermitian_square_energy {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (h : A.IsHermitian) (z : Fin k → ℂ) :
    fourierQuadratic (A^2) z = ((∑ i, ‖(A *ᵥ z) i‖^2 : ℝ):ℂ) := by
  rw [quadratic_eq_dot,sq,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  have e := Matrix.star_mulVec A z
  rw [h.eq] at e
  rw [← e]
  simp [dotProduct,Complex.conj_mul']

namespace DirichletFourierData
variable {n k : ℕ} (d : DirichletFourierData n k)

def f (ξ : Frequency n) := d.energyMoment 0 ξ
def E (ξ : Frequency n) := d.energyMoment 1 ξ / d.f ξ
def flux (ξ : Frequency n) := ∑ j, ξ j * d.current j ξ
def p (ξ : Frequency n) := d.flux ξ / (‖ξ‖*d.f ξ)

theorem f_eq (ξ : Frequency n) : d.f ξ = ∑ i, ‖d.z ξ i‖^2 := by simp [f,energyMoment]
theorem f_nonneg (ξ : Frequency n) : 0 ≤ d.f ξ := by rw [d.f_eq]; positivity

theorem z_zero {ξ : Frequency n} (hz : d.f ξ = 0) : ∀ i, d.z ξ i = 0 := by
  rw [d.f_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz
  intro i
  have h := hz i (mem_univ i)
  simpa using h

theorem f_energy (ξ : Frequency n) : d.f ξ*d.E ξ = d.energyMoment 1 ξ := by
  by_cases h : d.f ξ = 0
  · simp [h,energyMoment,d.z_zero h]
  · unfold E; field_simp

theorem f_current (ξ : Frequency n) : ‖ξ‖*d.p ξ*d.f ξ = d.flux ξ := by
  by_cases h : d.f ξ = 0
  · simp [h,flux,current,fourierQuadratic,d.z_zero h]
  by_cases hr : ‖ξ‖ = 0
  · have hh : ξ = 0 := norm_eq_zero.mp hr
    simp [hh,flux]
  · unfold p; field_simp

theorem variance_bound (ξ : Frequency n) :
    d.f ξ*(d.E ξ)^2 ≤ d.energyMoment 2 ξ := by
  have h := d.local_energy_variance ξ
  rw [← d.f_energy] at h
  change _ ≤ d.f ξ*_ at h
  by_cases hz : d.f ξ = 0
  · simp [hz,energyMoment,d.z_zero hz]
  · apply le_of_mul_le_mul_left (a := d.f ξ) _ (lt_of_le_of_ne (d.f_nonneg _) (Ne.symm hz))
    nlinarith only [h]

theorem compressed_eq (ξ : Frequency n) :
    d.compressedEnergy ξ = ∑ j, ∑ i, ‖(d.A j *ᵥ d.z ξ) i‖^2 := by
  have lin (C : Fin n → Matrix (Fin k) (Fin k) ℂ) :
      fourierQuadratic (∑ j, C j) (d.z ξ) = ∑ j, fourierQuadratic (C j) (d.z ξ) := by
    unfold fourierQuadratic
    simp only [Matrix.sum_apply,Finset.sum_mul]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  unfold compressedEnergy
  rw [lin]
  simp_rw [hermitian_square_energy _ (d.hermitian _) _]
  simp [← Complex.ofReal_pow]

theorem projected_current_variance (ξ : Frequency n) :
    d.f ξ*(d.p ξ)^2 ≤ d.compressedEnergy ξ := by
  have hc (j) : (d.current j ξ)^2 ≤ d.f ξ*(∑ i, ‖(d.A j *ᵥ d.z ξ) i‖^2) := by
    let x : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (d.z ξ)
    let y : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (d.A j *ᵥ d.z ξ)
    have h := norm_inner_le_norm (𝕜 := ℂ) x y
    have hr : |(inner ℂ x y).re| ≤ ‖x‖*‖y‖ := (Complex.abs_re_le_norm _).trans h
    have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hh
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hh
    simpa [current,quadratic_eq_dot,EuclideanSpace.inner_eq_star_dotProduct,x,y,d.f_eq] using hh
  have hvec := sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ξ j) (fun j => d.current j ξ)
  rw [← EuclideanSpace.real_norm_sq_eq] at hvec
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
  rw [← Finset.mul_sum,← d.compressed_eq] at hsum
  change (d.flux ξ)^2 ≤ _ at hvec
  rw [← d.f_current] at hvec
  have hf := d.f_nonneg ξ
  rw [d.compressed_eq]
  by_cases hz : d.f ξ = 0
  · rw [hz,zero_mul]; positivity
  by_cases hr : ‖ξ‖ = 0
  · simp [p,hr]; positivity
  have hpos : 0 < ‖ξ‖^2*d.f ξ := mul_pos (sq_pos_of_ne_zero hr) (lt_of_le_of_ne hf (Ne.symm hz))
  rw [← d.compressed_eq]
  apply le_of_mul_le_mul_left (a := ‖ξ‖^2*d.f ξ) _ hpos
  nlinarith only [hvec,mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖ξ‖)]

end DirichletFourierData
end Polya
