import DiffBases.Bernstein
import DiffBases.ContinuousFourier

open MeasureTheory Real
namespace DiffBases

/-- Degree-five kernel, scaled by the sum of its integer coefficients. -/
def quintic : Poly.Coeffs := [25558,45262,31200,16149,5742,1089]

theorem quintic_nonneg (t : ℝ) : 0 ≤ Poly.cosineSum t 0 quintic := by
  let z := t/2
  have ht : t = 2*z := by dsimp [z]; ring
  have h := sq_nonneg (66*Real.cos (5*z)+174*Real.cos (3*z)+260*Real.cos z)
  have hc5 : Real.cos (5*z) = 16*(Real.cos z)^5-20*(Real.cos z)^3+5*Real.cos z := by
    have e := Poly.cosineSum_eq [0,0,0,0,0,1] z
    norm_num [Poly.cosineSum,Poly.eval,Poly.expand,Poly.linearMul,Poly.add,Poly.scale] at e
    linarith
  have hc3 := Real.cos_three_mul z
  rw [hc5,hc3] at h
  rw [Poly.cosineSum_eq,ht,Real.cos_two_mul]
  norm_num [quintic,Poly.eval,Poly.expand,Poly.linearMul,Poly.add,Poly.scale]
  nlinarith only [h]

theorem quintic_mass : quintic.sum = 125000 := by decide

/-- Fourier modulus bounds control translated cosine integrals. -/
theorem translated_cos_le {μ : Measure ℝ} [IsFiniteMeasure μ] (ω z : ℝ) :
    (∫ x, cos (ω*(z-x)) ∂μ) ≤
      Real.sqrt ((∫ x, cos (ω*x) ∂μ)^2 + (∫ x, sin (ω*x) ∂μ)^2) := by
  have hc : Integrable (fun x : ℝ ↦ cos (ω*x)) μ := (integrable_const (1:ℝ)).mono'
    (by fun_prop) (Filter.Eventually.of_forall (fun _ ↦ abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩))
  have hs : Integrable (fun x : ℝ ↦ sin (ω*x)) μ := (integrable_const (1:ℝ)).mono'
    (by fun_prop) (Filter.Eventually.of_forall (fun _ ↦ abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩))
  simp_rw [mul_sub,cos_sub]
  rw [integral_add (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul]
  let a := ∫ x, cos (ω*x) ∂μ
  let b := ∫ x, sin (ω*x) ∂μ
  change cos (ω*z)*a + sin (ω*z)*b ≤ Real.sqrt (a^2+b^2)
  apply Real.le_sqrt_of_sq_le
  have e := Real.sin_sq_add_cos_sq (ω*z)
  nlinarith [sq_nonneg (sin (ω*z)*a - cos (ω*z)*b),
    congrArg (·*(a^2+b^2)) e]

end DiffBases
