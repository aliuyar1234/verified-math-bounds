import Polya.FourierData
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace Polya
open Finset MeasureTheory Matrix

/-- Component of the Fourier projection onto the line through η. -/
def gradientMultiplier {n : ℕ} (η : Frequency n) (i j : Fin n) : ℝ :=
  η i * η j / ‖η‖^2

theorem helmholtz_projection {n : ℕ} (η : Frequency n) (h : η ≠ 0) :
    (∑ j, gradientMultiplier η j j) = 1 ∧
    ∀ i j, ∑ k, gradientMultiplier η i k * gradientMultiplier η k j = gradientMultiplier η i j := by
  have hn := (norm_pos_iff.mpr h).ne'
  have sq : ∑ i, η i ^ 2 = ‖η‖^2 := (EuclideanSpace.real_norm_sq_eq η).symm
  constructor
  · simp only [gradientMultiplier,← pow_two,← Finset.sum_div,sq,div_self (pow_ne_zero _ hn)]
  · intro i j
    have e (k) : gradientMultiplier η i k * gradientMultiplier η k j =
        (η i*η j/(‖η‖^2)^2)*η k^2 := by dsimp [gradientMultiplier]; ring
    simp_rw [e,← Finset.mul_sum,sq]
    unfold gradientMultiplier
    field_simp

theorem helmholtz_pointwise_isometry {n : ℕ} (η : Frequency n) (h : η≠0) (a : ℂ) :
    ∑ j, ∑ i, ‖(gradientMultiplier η i j:ℂ)*a‖^2 = ‖a‖^2 := by
  have P := helmholtz_projection η h
  have eq (i j) : ‖(gradientMultiplier η i j:ℂ)*a‖^2 =
      (gradientMultiplier η j i*gradientMultiplier η i j)*‖a‖^2 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have sym : gradientMultiplier η i j=gradientMultiplier η j i := by
      unfold gradientMultiplier; ring
    rw [←sym,sq]
  simp_rw [eq,← Finset.sum_mul,P.2,P.1,one_mul]

/-- In Fourier coordinates the stacked map preserves the full L² energy.
Any choice of multiplier at zero gives the same integral. -/
theorem helmholtz_isometry_integral {n : ℕ} (hn : 0<n) (a : Frequency n → ℂ) :
    (∫ η : Frequency n, ∑ j, ∑ i, ‖(gradientMultiplier η i j:ℂ)*a η‖^2) = ∫ η, ‖a η‖^2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : Frequency n)] with η hη
  exact helmholtz_pointwise_isometry η hη (a η)

end Polya

