import Polya.RadialEnvelope
import Polya.FourierData

noncomputable section
namespace Polya.R1
open Set MeasureTheory

/-- Apply the certified radial supremum to a possibly direction-dependent
Fourier profile on full Euclidean frequency space. -/
theorem frequency_integral_mono {z : Trial} {R : ℚ} {t : ℕ} (hz : z.cutoffOK R = true)
    (hc : Cover z 0 R t) (f p E : Frequency z.n → ℝ)
    (ho : ∀ ξ, Occupation ‖ξ‖ (f ξ) (p ξ) (E ξ))
    (Y : Frequency z.n → ℝ) (hi : Integrable Y)
    (hY : ∀ ξ, Y ξ ≤ score z ‖ξ‖ (f ξ) (p ξ) (E ξ)) :
    (∫ ξ, Y ξ) ≤
      volume.real (Metric.ball (0 : Frequency z.n) 1) * ((t:ℝ)/10^18) := by
  have hn : 0 < z.n := by
    have h := hz
    simp only [Trial.cutoffOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1
  letI : NeZero z.n := ⟨hn.ne'⟩
  let G := radialMaximum z
  have hd : Module.finrank ℝ (Frequency z.n) = z.n := by simp [Frequency]
  have hn' : (z.n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hI,hbound⟩ := maximum_integral hz hc
  have integ : Integrable (fun ξ : Frequency z.n => G ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar,hd]
    have h := hI.const_mul ((z.n:ℝ)⁻¹)
    simpa [IntegrableOn,radial,G,smul_eq_mul,← mul_assoc,hn'] using h
  apply (integral_mono hi integ (fun ξ => (hY ξ).trans (score_le_maximum z (ho ξ)))).trans
  rw [integral_fun_norm_addHaar,hd,nsmul_eq_mul,smul_eq_mul]
  have h : (z.n:ℝ)*(∫ r in Ioi (0:ℝ), r^(z.n-1)*G r) ≤ (t:ℝ)/10^18 := by
    rw [← integral_const_mul]
    simpa [radial,G,mul_assoc] using hbound
  simpa [mul_assoc,mul_left_comm,mul_comm,smul_eq_mul] using
    mul_le_mul_of_nonneg_left h (measureReal_nonneg (μ := volume) (s := Metric.ball (0 : Frequency z.n) 1))

end Polya.R1
